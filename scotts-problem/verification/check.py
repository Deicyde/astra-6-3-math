"""Release integrity and optional PDF build. No test here proves a theorem."""
from pathlib import Path
from hashlib import sha256
import argparse
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "SHA256SUMS"

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def verify():
    rows = MANIFEST.read_text(encoding="utf-8").splitlines()
    seen = set()
    for line in rows:
        hexdigest, name = line.split("  ", 1)
        if not re.fullmatch("[a-f0-9]{64}", hexdigest) or name in seen:
            raise SystemExit("invalid or duplicate manifest entry")
        seen.add(name)
        if digest(ROOT / name) != hexdigest:
            raise SystemExit(f"hash mismatch: {name}")
    required = {"README.md", "PROJECT.md", "RELEASE.md", ".gitattributes",
                ".gitignore", "paper/scott.tex", "paper/scott.pdf",
                "verification/Inventory.md", "verification/Findings.md",
                "verification/Foundations.md", "verification/check.py"}
    if seen != required:
        raise SystemExit(f"manifest file set differs: {seen ^ required}")
    print(f"verified {len(rows)} file digests")

def build():
    dest = ROOT / "build"
    dest.mkdir(exist_ok=True)
    env = dict(os.environ, SOURCE_DATE_EPOCH="1797033600", FORCE_SOURCE_DATE="1")
    args = ["pdflatex", "-interaction=batchmode", "-halt-on-error",
            "-output-directory=build", "paper/scott.tex"]
    for _ in range(2):
        subprocess.run(args, cwd=ROOT, env=env, check=True)
    log = (dest / "scott.log").read_text(encoding="utf-8", errors="replace")
    issues = [s for s in log.splitlines() if "Warning" in s or
              "Overfull" in s or s.startswith("!")]
    if issues:
        raise SystemExit("\n".join(issues))
    pdf = dest / "scott.pdf"
    print("build complete, no logged warnings or overfull boxes")
    print("rebuilt PDF", digest(pdf))
    if digest(pdf) != digest(ROOT / "paper" / "scott.pdf"):
        print("PDF differs bytewise. Inspect engine, fonts, metadata and rendered output.")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="also run pdfLaTeX twice")
    args = parser.parse_args()
    verify()
    if args.build:
        build()
