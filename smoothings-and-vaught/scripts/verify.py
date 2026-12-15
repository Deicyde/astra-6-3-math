#!/usr/bin/env python3
"""Local package integrity and consistency checks. No network or proof checking."""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import re
import shutil
import tempfile
from urllib.parse import urlsplit, unquote

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "SHA256SUMS"
REQUIRED = {
    "PROJECT.md", "README.md",
    "formal/README.md", "formal/Spectrum.lean", "formal/cache-roots.txt",
    "formal/proof-lock.json", "manuscript/smoothings-and-vaught.pdf",
    "manuscript/smoothings-and-vaught.tex", "scripts/rebuild.py",
    "scripts/replay.py", "scripts/verify.py", "scripts/balls.py", "scripts/flags.py",
    "scripts/test_balls.py",
    "verification/CLAIMS.md", "verification/COMPUTATIONS.md",
    "verification/DETAILS.md", "verification/FINDINGS.md",
    "verification/RELEASE.md", "verification/SOURCES.md",
    "verification/lean-result.txt",
}


def require(test, reason):
    if not test:
        raise ValueError(reason)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify(root):
    expected = {}
    for ln in (root / MANIFEST).read_text(encoding="ascii").splitlines():
        m = re.fullmatch(r"([0-9a-f]{64})  ([-a-zA-Z0-9./_]+)", ln)
        require(m, "bad digest line")
        key = m[2]
        require(key in REQUIRED and key not in expected, f"unexpected entry {key}")
        expected[key] = m[1]
    require(set(expected) == REQUIRED, "file missing from digest list")
    actual = set()
    for p in root.rglob("*"):
        require(not p.is_symlink(), "no symbolic links in this release")
        if p.is_file() and "__pycache__" not in p.parts:
            actual.add(p.relative_to(root).as_posix())
    require(actual == REQUIRED | {MANIFEST}, f"package contents {actual ^ (REQUIRED | {MANIFEST})}")
    for name, sha in expected.items():
        p = root / name
        require(digest(p) == sha, "hash mismatch " + name)
        if p.suffix == ".pdf":
            require(p.read_bytes().startswith(b"%PDF-"), name)
            continue
        content = p.read_text(encoding="utf-8")
        if p.suffix == ".md":
            for link in re.findall(r"\[[^\]\n]*\]\(([^)\n]+)\)", content):
                parsed = urlsplit(link)
                if parsed.scheme:
                    require(parsed.scheme == "https", f"unexpected link in {name}")
                elif parsed.path:
                    path = (p.parent / unquote(parsed.path)).resolve()
                    require(path.is_relative_to(root) and path.is_file(),
                            f"local link in {name} to {link}")
    for file, prefix, count in [("CLAIMS", "C", 61), ("SOURCES", "S", 25),
                                ("FINDINGS", "F", 40)]:
        data = (root / "verification" / (file + ".md")).read_text(encoding="utf-8")
        entries = re.findall(r"^(?:## |\*\*)" + prefix + r"(\d\d)\.", data, re.M)
        require(entries == [f"{i:02}" for i in range(1, count+1)], file + " IDs")
    findings = (root / "verification/FINDINGS.md").read_text(encoding="utf-8")
    manuscript = "manuscript/smoothings-and-vaught."
    binding = re.findall(
        r"^\| D10, 43-page v1\.3\.0 \| \x60([0-9a-f]{64})\x60 \| "
        r"\x60([0-9a-f]{64})\x60 \|$", findings, re.M)
    require(binding == [(expected[manuscript+"tex"], expected[manuscript+"pdf"])],
            "current TeX/PDF binding")
    tex = (root / "manuscript/smoothings-and-vaught.tex").read_text(encoding="utf-8")
    labels = re.findall(r"\\label\{([^}]+)\}", tex)
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", tex))
    require(len(set(labels)) == len(labels) and refs <= set(labels), "TeX cross-references")
    cites = {k for match in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex)
             for k in match.split(",")}
    bib = set(re.findall(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", tex))
    require(cites == bib, "citation keys " + repr(cites ^ bib))
    print(f"{len(expected)} payload hashes, local file links, 61 claims, 25 sources, 40 findings, "
          f"{len(labels)} TeX labels, {len(bib)} citations OK")


def negative_test():
    with tempfile.TemporaryDirectory(prefix="sv-integrity-") as d:
        copy = Path(d).resolve() / "copy"
        shutil.copytree(ROOT, copy, ignore=shutil.ignore_patterns("__pycache__"))
        target = "formal/Spectrum.lean"
        p = copy / target
        raw = p.read_bytes()
        require(raw.count(b"Cardinal.aleph 1") == 1, "negative control setup")
        p.write_bytes(raw.replace(b"Cardinal.aleph 1", b"Cardinal.aleph 0"))
        try:
            verify(copy)
        except ValueError as e:
            require(str(e) == "hash mismatch " + target, f"unrelated failure: {e}")
            print("Altered spectrum file rejected by its digest.")
        else:
            raise ValueError("deliberately damaged file passed")
        p.write_bytes(raw)

        # Keep both correct digests in the ledger but swap their roles, then
        # refresh that file's checksum. The current binding must still fail.
        ledger = copy / "verification/FINDINGS.md"
        before = digest(ledger).encode("ascii")
        tex = digest(copy / "manuscript/smoothings-and-vaught.tex").encode("ascii")
        pdf = digest(copy / "manuscript/smoothings-and-vaught.pdf").encode("ascii")
        row = ledger.read_bytes()
        require(row.count(tex) == row.count(pdf) == 1, "binding control setup")
        ledger.write_bytes(row.replace(tex, b"@swap@").replace(pdf, tex).replace(b"@swap@", pdf))
        manifest = copy / MANIFEST
        manifest.write_bytes(manifest.read_bytes().replace(before, digest(ledger).encode("ascii")))
        try:
            verify(copy)
        except ValueError as e:
            require(str(e) == "current TeX/PDF binding", f"unrelated failure: {e}")
            print("Swapped manuscript bindings rejected after refreshing the ledger digest.")
        else:
            raise ValueError("swapped bindings passed")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--negative-test", action="store_true")
    args = ap.parse_args()
    verify(ROOT)
    if args.negative_test:
        negative_test()
