#!/usr/bin/env python3
"""Check a released copy. With --build, typeset into a fresh temporary directory."""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TEX = ROOT / "manuscript/evenness.tex"
PDF = TEX.with_suffix(".pdf")
FILES = {
    ".gitattributes", ".gitignore", "PROJECT.md", "README.md",
    "manuscript/evenness.tex", "manuscript/evenness.pdf",
    "scripts/identities.py", "scripts/verify.py",
    "verification/CLAIMS.md", "verification/FINDINGS.md",
    "verification/RELEASE.md", "verification/SOURCES.md",
}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_files() -> None:
    listed = {}
    for line in (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        found = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if not found or found[2] in listed:
            raise ValueError("malformed manifest or duplicate path")
        listed[found[2]] = found[1]
    if set(listed) != FILES:
        raise ValueError(f"wrong release inventory {set(listed) ^ FILES}")
    for name, expected in listed.items():
        path = ROOT / name
        if path.is_symlink() or digest(path) != expected:
            raise ValueError(f"invalid release file {name}")
    print(f"SHA-256 verified for {len(listed)} files.", flush=True)


def typeset(require_same: bool) -> None:
    with tempfile.TemporaryDirectory(prefix="evenness-") as tmp:
        work = Path(tmp)
        (work / TEX.name).write_bytes(TEX.read_bytes())
        for _ in range(3):
            subprocess.run(["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                            "-halt-on-error", TEX.name],
                           cwd=work, check=True, stdout=subprocess.DEVNULL)
        log = (work / "evenness.log").read_text(encoding="utf-8", errors="replace")
        problems = [line for line in log.splitlines()
                    if re.search(r"\bWarning:|Overfull|Underfull|^!", line)]
        if problems:
            raise RuntimeError("\n".join(problems))
        path = work / PDF.name
        same = digest(path) == digest(PDF)
        print(f"Rebuilt PDF SHA-256 {digest(path)}")
        print("Byte-identical with the release." if same
              else "Different PDF bytes. Check TeX versions and rendering.")
        if require_same and not same:
            raise RuntimeError("PDF byte comparison failed")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true")
    parser.add_argument("--require-same-pdf", action="store_true",
                        help="also build, then require identical PDF bytes")
    args = parser.parse_args()
    check_files()
    subprocess.run([sys.executable, str(ROOT / "scripts/identities.py")], check=True)
    if args.build or args.require_same_pdf:
        typeset(args.require_same_pdf)


if __name__ == "__main__":
    main()
