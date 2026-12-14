#!/usr/bin/env python3
"""Typeset the release source, add only running heads, then compare raster pages."""
from __future__ import annotations

import argparse
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import re
import shutil
import subprocess as sp
import tempfile

from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

PROJECT = Path(__file__).resolve().parents[1]
PAPER = PROJECT / "manuscript" / "smoothings-and-vaught"
HEADS = [
    "", "Paths and cuts", "Linear classification", "The homology action",
    "Stable tangent classes", "The open base", "Stabilization",
    "The compact correction", "Counting all smoothings",
    "The possible cardinalities", "Finite tables", "Decorated ideals",
    "Finite configurations", "Surviving representatives",
    "Classifying branches", "Atlases and reductions", "The thin example",
    "A computable example", "Finite records", "Testing label transformations",
    "An effective embedding", "Deciding ball containment", "References",
]


def need(cond, why):
    if not cond:
        raise ValueError(why)


def check_pdf(path):
    doc = PdfReader(path)
    need(len(doc.pages) == len(HEADS), "check pagination and running heads")
    need(len(doc.outline) >= 9, "missing outline")
    dests = doc.named_destinations
    links = set()
    internal = 0
    for page in doc.pages:
        need(abs(float(page.mediabox.width) - 612) < 0.2, "paper width")
        need(abs(float(page.mediabox.height) - 792) < 0.2, "paper height")
        for ref in page.get("/Annots", []):
            ann = ref.get_object()
            act = ann.get("/A", {})
            dest = ann.get("/Dest") or act.get("/D")
            if isinstance(dest, str):
                need(dest in dests, f"missing destination {dest}")
                internal += 1
            if "/URI" in act:
                url = str(act["/URI"])
                need(url.startswith("https://"), f"unexpected link {url}")
                links.add(url)
    need(len(links) >= 10 and internal >= 20, "too few links")
    return (len(doc.pages), len(dests), internal, sorted(links))


def add_heads(src, dest):
    packet = BytesIO()
    cv = Canvas(packet, pagesize=(612, 792), pageCompression=1, invariant=1)
    for n, tag in enumerate(HEADS):
        if n:
            cv.setStrokeColor(HexColor("#BCD1CE"))
            cv.setLineWidth(0.45)
            cv.line(80, 731, 532, 731)
            cv.setFillColor(HexColor("#315161"))
            cv.setFont("Helvetica-Bold", 8)
            cv.drawString(80, 739, "SMOOTH STRUCTURES UP TO DIFFEOMORPHISM")
            cv.setFillColor(HexColor("#066760"))
            cv.setFont("Helvetica", 8.3)
            cv.drawRightString(532, 739, tag)
        cv.showPage()
    cv.save()
    stamps = PdfReader(packet)
    out = PdfWriter(clone_from=PdfReader(src))
    for n, page in enumerate(out.pages):
        if n:
            page.merge_page(stamps.pages[n], over=True, expand=False)
    out.add_metadata({
        "/Title": "An open manifold with exactly \u2135\u2081 smooth structures up to diffeomorphism",
        "/Subject": "Realizing orbits of final segments by all smoothings of a single open manifold",
        "/Author": "ChatGPT",
        "/Creator": "LaTeX and ReportLab",
    })
    with dest.open("wb") as f:
        out.write(f)


def raster(d, pdf, label):
    sp.run(["pdftoppm", "-scale-to", "1260", str(pdf), str(d / label)], check=True)
    pages = sorted(d.glob(label + "-*.ppm"))
    need(len(pages) == len(HEADS), "wrong number of rendered pages")
    return [sha256(p.read_bytes()).hexdigest() for p in pages]


def build(args, d):
    source = PAPER.with_suffix(".tex")
    name = source.name
    shutil.copyfile(source, d / name)
    cmd = ["tectonic"]
    if args.cached:
        cmd.append("-C")
    if args.font_root:
        for sub in ("opentype/public/lm", "tfm/public/cm", "type1/public/amsfonts/cm",
                    "tfm/public/amsfonts/symbols", "type1/public/amsfonts/symbols",
                    "tfm/public/amsfonts/cmextra", "type1/public/amsfonts/cmextra"):
            font_dir = (args.font_root / sub).resolve(strict=True)
            cmd += ["-Z", "search-path=" + str(font_dir)]
    sp.run([*cmd, "--keep-logs", name], cwd=d, check=True)
    log = (d / source.with_suffix(".log").name).read_text(encoding="utf-8", errors="replace")
    problems = re.findall(r"(?im)^.*(?:overfull|undefined references|undefined citations|"
                          r"citation .+ undefined|reference .+ undefined|missing character).*$", log)
    need(not problems, "\n".join(problems))
    plain = d / source.with_suffix(".pdf").name
    before = check_pdf(plain)
    dest = d / "release.pdf"
    add_heads(plain, dest)
    result = check_pdf(dest)
    need(result == before, "link or outline structure changed")
    print("pages, destinations, internal links, unique URLs", *result[:3], len(result[3]))
    if args.links:
        print(*result[3], sep="\n")
    if args.write_new:
        with args.write_new.open("xb") as out, dest.open("rb") as src:
            shutil.copyfileobj(src, out)
        print("created", args.write_new.name)
    else:
        original = PAPER.with_suffix(".pdf")
        need(check_pdf(original) == result, "release link targets changed")
        expected = raster(d, original, "archived")
        actual = raster(d, dest, "rebuilt")
        errors = [i+1 for i, (x, y) in enumerate(zip(expected, actual)) if x != y]
        need(not errors, f"raster differences on pages {errors}. Check fonts and toolchain.")
        print(f"Matched {len(actual)} rasters at 1260 pixels on the long side.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cached", action="store_true", help="use Tectonic's cached resources only")
    ap.add_argument("--font-root", type=Path, help="optional MiKTeX fonts directory")
    ap.add_argument("--links", action="store_true", help="list external link targets")
    ap.add_argument("--write-new", type=Path, help="author mode, create a new PDF instead of comparing")
    with tempfile.TemporaryDirectory(prefix="sv-pdf-") as td:
        build(ap.parse_args(), Path(td))
