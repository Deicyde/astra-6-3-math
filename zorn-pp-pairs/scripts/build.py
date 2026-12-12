"""Typeset in a fresh directory. The default leaves the published PDF untouched."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "manuscript" / "zorn-pp-pairs.tex"
PUBLISHED = SOURCE.with_suffix(".pdf")
EPOCH = "1797033600"  # midnight UTC, 12 December 2026


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check-bytes", action="store_true",
                      help="require the same bytes as the tagged PDF")
    mode.add_argument("--install", action="store_true",
                      help="maintainer action, replace the distributed PDF")
    args = parser.parse_args()
    env = dict(os.environ, SOURCE_DATE_EPOCH=EPOCH, FORCE_SOURCE_DATE="1", TZ="UTC")
    engine = shutil.which("pdflatex")
    if not engine:
        raise SystemExit("Install pdfLaTeX and the packages used by the manuscript.")
    version = subprocess.check_output([engine, "--version"], env=env).decode(errors="replace")
    print(version.splitlines()[0])
    dest = ROOT / "build"
    dest.mkdir(exist_ok=True)
    tmp = Path(tempfile.mkdtemp(prefix="typeset-", dir=dest))
    print("Working directory", tmp.relative_to(ROOT))
    shutil.copyfile(SOURCE, tmp / SOURCE.name)
    cmd = [engine, "-no-shell-escape", "-interaction=nonstopmode",
           "-halt-on-error", "-file-line-error", SOURCE.name]
    if "miktex" in version.lower():
        cmd.insert(1, "--disable-installer")
    for run in (1, 2, 3):
        result = subprocess.run(cmd, cwd=tmp, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, check=False)
        (tmp / f"pass-{run}.txt").write_bytes(result.stdout)
        if result.returncode:
            raise SystemExit(result.stdout[-3000:].decode(errors="replace"))
    log = (tmp / SOURCE.with_suffix(".log").name).read_text(errors="replace")
    # There is no EPS input. Keep shell escape disabled.
    benign = "Package epstopdf Warning: Shell escape feature is not enabled."
    warning = re.compile(r"(?:LaTeX|Package \S+|Class \S+|Font) Warning:|Missing character:"
                         r"|Overfull \\[hv]box|multiply defined|undefined references"
                         r"|Rerun to get|destination with the same identifier")
    issues = [line for line in log.splitlines() if warning.search(line) and line.strip() != benign]
    if issues:
        raise SystemExit("Inspect final log\n" + "\n".join(issues))
    pdf = (tmp / PUBLISHED.name).read_bytes()
    if not (pdf.startswith(b"%PDF-") and pdf.rstrip().endswith(b"%%EOF")):
        raise SystemExit("Invalid PDF envelope")
    print(next(line for line in log.splitlines() if "Output written on " in line))
    print("SHA-256", hashlib.sha256(pdf).hexdigest())
    if args.check_bytes:
        if PUBLISHED.read_bytes() != pdf:
            raise SystemExit("PDF byte mismatch. Check the engine, package and font versions.")
        print("Rebuild matches the published PDF byte for byte.")
    if args.install:
        PUBLISHED.write_bytes(pdf)
        print("Installed", PUBLISHED.relative_to(ROOT))


if __name__ == "__main__":
    main()
