#!/usr/bin/env python3
"""Rebuild the standalone AMS paper and compare links and rendered pages."""
from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess as sp
import tempfile

from pypdf import PdfReader

PAPER = Path(__file__).resolve().parents[1] / "manuscript" / "smoothings-and-vaught"


def need(ok, message):
    if not ok:
        raise ValueError(message)


def typeset(d, miktex):
    tex = PAPER.with_suffix(".tex")
    shutil.copyfile(tex, d / tex.name)
    cmd = ["pdflatex"]
    if miktex:
        cmd.append("--disable-installer")
    cmd.extend(["-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode",
                "-file-line-error", tex.name])
    for _ in range(3):
        p = sp.run(cmd, cwd=d, stdout=sp.PIPE, stderr=sp.STDOUT)
        need(p.returncode == 0, p.stdout.decode("utf-8", "replace")[-3000:])
    log = (d / tex.with_suffix(".log").name).read_text(encoding="utf-8", errors="replace")
    print(log.splitlines()[0])
    bad = re.findall(r"(?im)^.*(?:overfull|underfull|missing character|undefined references|"
                     r"undefined citations|multiply defined|warning[: (]|rerun to get).*$", log)
    need(not bad, "\n".join(bad))
    return d / tex.with_suffix(".pdf").name


def check_pdf(path):
    doc = PdfReader(path)
    names = doc.named_destinations
    links, urls, fonts = [], set(), set()

    def headings(items):
        for item in items:
            if isinstance(item, list):
                yield from headings(item)
            else:
                n = doc.get_destination_page_number(item)
                need(n is not None and 0 <= n < len(doc.pages), "bad outline target")
                yield (item.title, n)

    outline = list(headings(doc.outline))
    need(len(outline) >= 10 and outline[-1][0] == "References", "incomplete outline")
    for n, page in enumerate(doc.pages):
        need(abs(float(page.mediabox.width) - 612) < 0.2, "paper width")
        need(abs(float(page.mediabox.height) - 792) < 0.2, "paper height")
        for entry in page["/Resources"]["/Font"].values():
            font = entry.get_object()
            desc = font["/FontDescriptor"]
            need(any(key in desc for key in ("/FontFile", "/FontFile2", "/FontFile3")),
                 "unembedded font " + str(font["/BaseFont"]))
            fonts.add(str(font["/BaseFont"]).split("+")[-1])
        for entry in page.get("/Annots", []):
            link = entry.get_object()
            action = link.get("/A", {})
            if "/URI" in action:
                url = str(action["/URI"])
                need(url.startswith("https://"), f"unexpected URL {url}")
                urls.add(url)
                links.append((n, url))
            else:
                dest = link.get("/Dest") or action.get("/D")
                need(isinstance(dest, str) and dest in names, f"missing target {dest}")
                links.append((n, str(dest)))
    targets = {str(k): doc.get_destination_page_number(v) for k, v in names.items()}
    need(all(v is not None and 0 <= v < len(doc.pages) for v in targets.values()),
         "destination outside document")
    need(len(urls) >= 10 and len(links) >= 50, "incomplete links")
    return len(doc.pages), outline, targets, links, sorted(urls), sorted(fonts)


def raster(d, pdf, name, count):
    sp.run(["pdftoppm", "-scale-to", "1260", str(pdf), str(d / name)], check=True)
    pages = sorted(d.glob(name + "-*.ppm"))
    need(len(pages) == count, "wrong number of rendered pages")
    return [sha256(p.read_bytes()).hexdigest() for p in pages]


def compare(args, d):
    archived = PAPER.with_suffix(".pdf")
    rebuilt = typeset(d, args.miktex)
    info = check_pdf(rebuilt)
    need(info == check_pdf(archived), "pagination, links, headings or fonts changed")
    pages, outline, targets, links, urls, fonts = info
    internal = sum(url not in urls for _, url in links)
    print(f"{pages} pages, {len(outline)} headings, {len(targets)} named destinations, "
          f"{internal} internal links, {len(urls)} distinct URLs, {len(fonts)} embedded fonts")
    if args.links:
        print(*urls, sep="\n")
    expected = raster(d, archived, "archived", pages)
    actual = raster(d, rebuilt, "rebuilt", pages)
    errors = [i for i, pair in enumerate(zip(expected, actual), 1) if pair[0] != pair[1]]
    need(not errors, f"Different pages {errors}. Check font and TeX versions.")
    print(f"Matched all {pages} page rasters at 1260 pixels on the long side.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--miktex", action="store_true", help="disable MiKTeX package installation")
    ap.add_argument("--links", action="store_true", help="list external link targets")
    with tempfile.TemporaryDirectory(prefix="sv-pdf-") as td:
        compare(ap.parse_args(), Path(td))
