#!/usr/bin/env python3
"""
Pembangun data latih dari dump Wikipedia (Simple English + Indonesia).

- Membaca dump format multistream langsung dari server (tanpa simpan file besar).
- Bisa DILANJUTKAN: posisi terakhir disimpan di progress.json (offset byte
  pada batas aliran bz2), jadi tiap putaran Actions melanjutkan, bukan mengulang.
- Keluaran: teks_<sumber>_<nomor>.jsonl.zst (satu artikel bersih per baris),
  progress.json, status.txt ("lanjut" / "selesai" / "uji"), CATATAN.md.

Contoh:
  python scripts/build_data.py --sumber wiki_simple,wiki_id --kerja work --keluar out
"""
import argparse
import bz2
import gzip
import hashlib
import html
import json
import os
import re
import sys
import time
from datetime import datetime, timezone

import requests

try:
    import zstandard as zstd
except ImportError:  # cadangan agar tetap jalan; di Actions zstandard dipasang
    zstd = None

EKSTENSI = ".jsonl.zst" if zstd else ".jsonl.gz"
UA = "bayi-ai-data-builder/1.0 (https://github.com/%s)" % os.environ.get("GITHUB_REPOSITORY", "unknown")

# Urutan di sini = urutan pemakaian untuk latihan (Inggris sederhana dulu, lalu Indonesia).
SUMBER = {
    "wiki_simple": {
        "url": "https://dumps.wikimedia.org/simplewiki/latest/simplewiki-latest-pages-articles-multistream.xml.bz2",
        "situs": "https://simple.wikipedia.org/wiki/",
        "ket": "Simple English Wikipedia (basis bahasa Inggris)",
    },
    "wiki_id": {
        "url": "https://dumps.wikimedia.org/idwiki/latest/idwiki-latest-pages-articles-multistream.xml.bz2",
        "situs": "https://id.wikipedia.org/wiki/",
        "ket": "Wikipedia Bahasa Indonesia",
    },
}

# Bagian akhir artikel yang tidak berisi kalimat berguna: berhenti membaca di sini.
BERHENTI = {
    "referensi", "catatan kaki", "pranala luar", "tautan luar", "pautan luar", "lihat pula",
    "daftar pustaka", "bacaan lanjutan", "bacaan lebih lanjut", "bibliografi", "pustaka",
    "rujukan", "daftar acuan", "pranala eksternal", "catatan", "sumber",
    "references", "external links", "see also", "notes", "further reading", "sources",
    "footnotes", "other websites", "related pages",
}

# ---------------------------------------------------------------- pembersihan
RE_PAGE = re.compile(r"<page>(.*?)</page>", re.S)
RE_JUDUL = re.compile(r"<title>(.*?)</title>", re.S)
RE_NS = re.compile(r"<ns>(\d+)</ns>")
RE_TEKS = re.compile(r"<text[^>]*>(.*?)</text>", re.S)
RE_DISAMBIG = re.compile(r"\{\{\s*(disambig|disambiguasi|disambiguation|hndis|geodis|dab|surname|given name)", re.I)
RE_KOMENTAR = re.compile(r"<!--.*?-->", re.S)
RE_REF_KOSONG = re.compile(r"<ref[^>/]*/>")
RE_REF = re.compile(r"<ref[^>]*>.*?</ref>", re.S)
RE_BLOK = re.compile(
    r"<(gallery|math|code|source|syntaxhighlight|timeline|imagemap|score|poem|pre|nowiki)[^>]*>.*?</\1>",
    re.S | re.I)
RE_TABEL = re.compile(r"\{\|.*?\|\}", re.S)
RE_TEMPLAT = re.compile(r"\{\{[^{}]*\}\}")
NS_TAUTAN = (r"(?:berkas|file|image|gambar|kategori|category|templat|template|media|wikipedia|"
             r"pranala|special|istimewa|bantuan|help|portal)")
RE_TAUTAN_NS = re.compile(r"\[\[\s*" + NS_TAUTAN + r"\s*:[^\[\]]*\]\]", re.I)
RE_TAUTAN = re.compile(r"\[\[(?:[^\[\]|]*\|)?([^\[\]|]*)\]\]")
RE_TAUTAN_LUAR = re.compile(r"\[(?:https?:)?//[^\s\]]+\s*([^\]]*)\]")
RE_URL = re.compile(r"https?://\S+")
RE_TEBAL = re.compile(r"'{2,}")
RE_BR = re.compile(r"<br\s*/?>", re.I)
RE_TAG = re.compile(r"<[^>]+>")
RE_MAGIC = re.compile(r"__[A-Z]+__")
RE_HEAD = re.compile(r"^=+\s*(.*?)\s*=+$")
RE_SPASI = re.compile(r"\s+")
RE_SPASI_TANDA = re.compile(r"\s+([.,;:!?)])")
RE_KURUNG_KOSONG = re.compile(r"\(\s*[,;]?\s*\)")


def bersihkan(w):
    w = html.unescape(w)  # lepas escape XML (&lt;ref&gt; -> <ref>)
    w = RE_KOMENTAR.sub("", w)
    w = RE_REF_KOSONG.sub("", w)
    w = RE_REF.sub("", w)
    w = RE_BLOK.sub("", w)
    w = RE_TABEL.sub("", w)
    for _ in range(25):  # templat bersarang: buang dari yang terdalam
        baru = RE_TEMPLAT.sub("", w)
        if baru == w:
            break
        w = baru
    for _ in range(10):  # tautan bersarang (mis. keterangan gambar)
        awal = w
        w = RE_TAUTAN_NS.sub("", w)
        w = RE_TAUTAN.sub(r"\1", w)
        if w == awal:
            break
    w = RE_TAUTAN_LUAR.sub(r"\1", w)
    w = RE_URL.sub("", w)
    w = RE_TEBAL.sub("", w)
    w = RE_BR.sub(" ", w)
    w = RE_TAG.sub("", w)
    w = RE_MAGIC.sub("", w)
    return html.unescape(w)  # &nbsp; dan sejenisnya


def paragraf_ok(p):
    if len(p) < 50:
        return False
    if sum(c.isalpha() for c in p) / len(p) < 0.70:
        return False
    if p[-1] not in ".!?\"')”’":
        return False
    if any(x in p for x in ("|", "{", "}", "[[", "]]")):
        return False
    return True


def ekstrak(wikitext):
    paragraf = []
    for baris in bersihkan(wikitext).split("\n"):
        b = baris.strip()
        if not b:
            continue
        m = RE_HEAD.match(b)
        if m:
            if m.group(1).strip().lower() in BERHENTI:
                break
            continue
        if b[0] in "*#;:|!{}=":
            continue
        b = RE_SPASI.sub(" ", b)
        b = RE_SPASI_TANDA.sub(r"\1", b)
        b = RE_KURUNG_KOSONG.sub("", b)
        b = RE_SPASI.sub(" ", b).strip()
        if paragraf_ok(b):
            paragraf.append(b)
    return "\n\n".join(paragraf)


def proses_halaman(xml, hitung):
    """Kembalikan (judul, teks) atau None. 'hitung' mencatat alasan dilewati."""
    m = RE_NS.search(xml)
    if not m or m.group(1) != "0":
        hitung["bukan_artikel"] += 1
        return None
    if "<redirect" in xml:
        hitung["redirect"] += 1
        return None
    mt = RE_TEKS.search(xml)
    if not mt:
        hitung["kosong"] += 1
        return None
    mentah = mt.group(1)
    if RE_DISAMBIG.search(html.unescape(mentah)):
        hitung["disambiguasi"] += 1
        return None
    teks = ekstrak(mentah)
    if len(teks) < 250:
        hitung["terlalu_pendek"] += 1
        return None
    judul = html.unescape(RE_JUDUL.search(xml).group(1)) if RE_JUDUL.search(xml) else ""
    return judul, teks


# ---------------------------------------------------------------- pembacaan dump
def _buka(url, offset):
    """Kembalikan (iterator potongan byte, ukuran total berkas)."""
    if url.startswith(("http://", "https://")):
        h = {"User-Agent": UA}
        if offset:
            h["Range"] = "bytes=%d-" % offset
        r = requests.get(url, headers=h, stream=True, timeout=(30, 120))
        r.raise_for_status()
        if offset and r.status_code != 206:
            r.close()
            raise RuntimeError("Server tidak mendukung Range; tidak bisa melanjutkan.")
        if r.status_code == 206:
            total = int(r.headers["Content-Range"].rsplit("/", 1)[1])
        else:
            total = int(r.headers.get("Content-Length", 0)) or None

        def gen():
            try:
                for c in r.iter_content(1 << 20):
                    if c:
                        yield c
            finally:
                r.close()
        return gen(), total
    path = url[7:] if url.startswith("file://") else url  # berkas lokal (untuk uji)

    def gen_lokal():
        with open(path, "rb") as f:
            f.seek(offset)
            while True:
                c = f.read(1 << 18)
                if not c:
                    break
                yield c
    return gen_lokal(), os.path.getsize(path)


def _pecah_aliran(potongan, offset):
    """Pecah byte multistream bz2 menjadi (teks_aliran, offset_akhir_aliran)."""
    dec = bz2.BZ2Decompressor()
    buf = []
    pos = offset
    for chunk in potongan:
        data = chunk
        while data:
            buf.append(dec.decompress(data))
            if dec.eof:
                sisa = dec.unused_data
                akhir = pos + len(data) - len(sisa)
                yield b"".join(buf).decode("utf-8", "replace"), akhir
                buf = []
                dec = bz2.BZ2Decompressor()
                data = sisa
                pos = akhir
            else:
                pos += len(data)
                data = b""
    if any(buf):
        raise EOFError("aliran bz2 terpotong")


def aliran(url, p):
    """Generator (teks, offset_akhir). Otomatis mencoba ulang dari batas aliran terakhir."""
    offset = p["offset"]
    gagal = 0
    while True:
        gen = None
        try:
            potongan, total = _buka(url, offset)
            if p.get("total") and total != p["total"]:
                raise RuntimeError(
                    "Ukuran dump berubah (%s -> %s): dump Wikipedia baru terbit. "
                    "Hapus progress.json dari Release terakhir jika ingin mulai ulang, "
                    "atau biarkan sumber ini dianggap selesai." % (p["total"], total))
            p["total"] = total
            gen = _pecah_aliran(potongan, offset)
            for teks, batas in gen:
                yield teks, batas
                offset = batas
            return
        except (requests.RequestException, OSError, EOFError) as e:
            gagal += 1
            print("  ! gangguan baca (%s); coba ulang %d/5" % (e, gagal), flush=True)
            if gagal > 5:
                raise
            time.sleep(10 * gagal)
        finally:
            if gen is not None:
                gen.close()


# ---------------------------------------------------------------- penulisan
class Penulis:
    def __init__(self, folder, sumber, nomor, ukuran_maks):
        self.folder, self.sumber, self.nomor, self.ukuran_maks = folder, sumber, nomor, ukuran_maks
        self.fh = self.w = None
        self.n = 0
        self.nama = None
        self.selesai = []  # daftar berkas yang sudah ditutup: dict

    def _buka(self):
        self.nama = "teks_%s_%04d%s" % (self.sumber, self.nomor, EKSTENSI)
        self.fh = open(os.path.join(self.folder, self.nama), "wb")
        if zstd:
            self.w = zstd.ZstdCompressor(level=10).stream_writer(self.fh)
        else:
            self.w = gzip.GzipFile(fileobj=self.fh, mode="wb", compresslevel=6)
        self.n = 0

    def tulis(self, obj):
        if self.w is None:
            self._buka()
        self.w.write((json.dumps(obj, ensure_ascii=False) + "\n").encode("utf-8"))
        self.n += 1
        if self.n % 200 == 0 and self.fh.tell() >= self.ukuran_maks:
            self.tutup()

    def tutup(self):
        if self.w is None:
            return
        self.w.close()
        if not self.fh.closed:
            self.fh.close()
        ukuran = os.path.getsize(os.path.join(self.folder, self.nama))
        self.selesai.append({"nama": self.nama, "artikel": self.n, "ukuran": ukuran})
        self.w = self.fh = None
        self.nomor += 1


# ---------------------------------------------------------------- proses utama
def proses_sumber(nama, p, args, mulai):
    cfg = SUMBER[nama]
    url = args.timpa.get(nama, cfg["url"])
    pen = Penulis(args.keluar, nama, p["shard"], args.ukuran_shard)
    sudah = set()
    n_run = 0
    hitung = {k: 0 for k in ("bukan_artikel", "redirect", "kosong", "disambiguasi", "terlalu_pendek", "duplikat")}
    selesai = False
    t_log = time.time()
    gen = aliran(url, p)
    try:
        for teks_aliran, batas in gen:
            for m in RE_PAGE.finditer(teks_aliran):
                p["halaman"] += 1
                hasil = proses_halaman(m.group(1), hitung)
                if hasil is None:
                    continue
                judul, teks = hasil
                h = hashlib.md5(teks.encode("utf-8")).digest()[:8]
                if h in sudah:
                    hitung["duplikat"] += 1
                    continue
                sudah.add(h)
                pen.tulis({"sumber": nama, "judul": judul,
                           "url": cfg["situs"] + judul.replace(" ", "_"), "teks": teks})
                p["artikel"] += 1
                n_run += 1
            p["offset"] = batas  # aman: semua halaman aliran ini sudah ditulis
            if time.time() - t_log > 120:
                t_log = time.time()
                persen = (100.0 * batas / p["total"]) if p.get("total") else 0
                print("  [%s] %.1f%% | halaman %d | artikel %d" % (nama, persen, p["halaman"], p["artikel"]), flush=True)
            if time.time() - mulai > args.anggaran_detik:
                print("  anggaran waktu habis, berhenti di batas aliran.", flush=True)
                break
            if args.maks_artikel and n_run >= args.maks_artikel:
                break
        else:
            selesai = True
    finally:
        gen.close()
        pen.tutup()
    p["selesai"] = selesai
    p["shard"] = pen.nomor
    for k, v in hitung.items():
        p["dilewati"][k] = p["dilewati"].get(k, 0) + v
    persen = (100.0 * p["offset"] / p["total"]) if p.get("total") else 0
    print("[%s] +%d artikel (total %d) | halaman dibaca %d | %.1f%% | selesai=%s"
          % (nama, n_run, p["artikel"], p["halaman"], persen, selesai), flush=True)
    return pen.selesai, n_run


def ukuran_manusia(b):
    for s in ("B", "KB", "MB", "GB"):
        if b < 1024 or s == "GB":
            return "%.1f %s" % (b, s)
        b /= 1024.0


def tulis_catatan(args, progres, berkas, semua_selesai, uji):
    waktu = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
    L = ["# Data latih Bayi AI", "", "Dibuat: %s" % waktu, ""]
    L += ["## Isi rilis ini", "", "| Berkas | Sumber | Artikel | Ukuran |", "|---|---|---|---|"]
    if berkas:
        for b in berkas:
            L.append("| %s | %s | %d | %s |" % (b["nama"], b["sumber"], b["artikel"], ukuran_manusia(b["ukuran"])))
    else:
        L.append("| (tidak ada data baru di putaran ini) | | | |")
    L += ["", "## Urutan pemakaian (PENTING)", "",
          "1. Kumpulkan semua rilis `data-*`, urutkan dari tanggal terlama ke terbaru.",
          "2. Satu sumber = satu deret berkas berurutan nomor (`_0001`, `_0002`, ...). Jangan diacak antar-nomor kalau ingin pengurutan sumber terjaga.",
          "3. Urutan sumber untuk latihan: **`wiki_simple` dulu** (Inggris sederhana, basis Inggris), "
          "**lalu `wiki_id`** (Indonesia).",
          "4. Data ini hanya korpus teks umum. Kartu kata, dialog, dan perintah agent dibuat terpisah.", ""]
    L += ["## Posisi progres", ""]
    for nama in SUMBER:
        p = progres.get(nama)
        if not p:
            continue
        persen = (100.0 * p["offset"] / p["total"]) if p.get("total") else 0
        L.append("- **%s** (%s): %s, %.1f%% dump terbaca, %d artikel diterima dari %d halaman, nomor berkas berikutnya %d."
                 % (nama, SUMBER[nama]["ket"], "SELESAI" if p["selesai"] else "belum selesai",
                    persen, p["artikel"], p["halaman"], p["shard"]))
        if p.get("dilewati"):
            L.append("  - Dilewati: " + ", ".join("%s=%d" % kv for kv in sorted(p["dilewati"].items())))
    L += ["", "Status keseluruhan: **%s**" % ("SEMUA SELESAI" if semua_selesai else "masih berlanjut"), ""]
    L += ["## Format", "",
          "Tiap baris satu artikel (JSON): `sumber`, `judul`, `url`, `teks` (paragraf dipisah baris kosong).", "",
          "```python",
          "import io, json, zstandard",
          "with open(path, 'rb') as f:",
          "    for baris in io.TextIOWrapper(zstandard.ZstdDecompressor().stream_reader(f), encoding='utf-8'):",
          "        d = json.loads(baris)",
          "```", "",
          "## Lisensi dan atribusi", "",
          "Teks berasal dari Wikipedia, berlisensi CC BY-SA 4.0. Judul dan URL asal ada di setiap baris untuk atribusi. "
          "Aturan lisensi untuk model hasil latihan belum tegas secara hukum; periksa sendiri sebelum menyebarkan data atau model."]
    if uji:
        L += ["", "> Putaran UJI: dibatasi %d artikel per sumber, bukan data penuh." % args.maks_artikel]
    with open(os.path.join(args.keluar, "CATATAN.md"), "w", encoding="utf-8") as f:
        f.write("\n".join(L) + "\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sumber", default="wiki_simple,wiki_id")
    ap.add_argument("--kerja", default="work")
    ap.add_argument("--keluar", default="out")
    ap.add_argument("--anggaran-detik", type=int, default=17100)
    ap.add_argument("--ukuran-shard", type=int, default=1_500_000_000)
    ap.add_argument("--maks-artikel", type=int, default=0, help="batas artikel per sumber (mode uji)")
    ap.add_argument("--timpa", action="append", default=[], help="nama=path_atau_url (untuk pengujian)")
    args = ap.parse_args()
    args.timpa = dict(t.split("=", 1) for t in args.timpa)
    mulai = time.time()

    os.makedirs(args.keluar, exist_ok=True)
    os.makedirs(args.kerja, exist_ok=True)
    daftar = [s.strip() for s in args.sumber.split(",") if s.strip()]
    for s in daftar:
        if s not in SUMBER:
            sys.exit("Sumber tidak dikenal: %s (pilihan: %s)" % (s, ", ".join(SUMBER)))

    pf = os.path.join(args.kerja, "progress.json")
    progres = json.load(open(pf, encoding="utf-8")) if os.path.exists(pf) else {}
    for s in daftar:
        progres.setdefault(s, {"offset": 0, "total": None, "selesai": False, "shard": 1,
                               "artikel": 0, "halaman": 0, "dilewati": {}})

    berkas = []
    for s in daftar:
        p = progres[s]
        if p["selesai"]:
            print("[%s] sudah selesai, dilewati." % s, flush=True)
            continue
        if time.time() - mulai > args.anggaran_detik:
            break
        selesai_berkas, _ = proses_sumber(s, p, args, mulai)
        for b in selesai_berkas:
            b["sumber"] = s
            berkas.append(b)

    semua_selesai = all(progres[s]["selesai"] for s in daftar)
    uji = bool(args.maks_artikel)
    with open(os.path.join(args.keluar, "progress.json"), "w", encoding="utf-8") as f:
        json.dump(progres, f, indent=1)
    with open(os.path.join(args.keluar, "status.txt"), "w") as f:
        f.write("uji" if uji else ("selesai" if semua_selesai else "lanjut"))
    tulis_catatan(args, progres, berkas, semua_selesai, uji)
    print("Selesai putaran: %d berkas, status=%s" % (len(berkas), "uji" if uji else ("selesai" if semua_selesai else "lanjut")))


if __name__ == "__main__":
    main()
