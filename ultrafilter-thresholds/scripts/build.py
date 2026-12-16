"""Build the paper from a fresh directory. No network or shell escape."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PAPER = "ultrafilter-thresholds"
PROBLEMS = re.compile(
    r"Overfull \\[hv]box|LaTeX Warning:|Package .* Warning:|Missing character:"
    r"|multiply defined|undefined references|Rerun to get|destination with the same"
)


def build(name, args, env):
    folder = ROOT / "manuscript"
    source = folder / (name + ".tex")
    target = source.with_suffix(".pdf")
    build_dir = ROOT / "build"
    build_dir.mkdir(exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix=name + "-", dir=build_dir))
    print("Building", name, "in", work.relative_to(ROOT), flush=True)
    shutil.copyfile(source, work / source.name)
    cmd = ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
           "-halt-on-error", "-file-line-error", source.name]
    for step in range(1, 4):
        result = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, check=False)
        (work / f"pass-{step}.txt").write_bytes(result.stdout)
        if result.returncode:
            raise SystemExit(result.stdout[-2500:].decode(errors="replace"))
    log = (work / (name + ".log")).read_text(errors="replace")
    # No manuscript uses EPS. The engine is deliberately run without shell escape.
    ignored = "Package epstopdf Warning: Shell escape feature is not enabled."
    problems = [line for line in log.splitlines()
                if PROBLEMS.search(line) and line.strip() != ignored]
    if problems:
        raise SystemExit("Inspect final log.\n" + "\n".join(problems))
    pdf = work / target.name
    data = pdf.read_bytes()
    if not data.startswith(b"%PDF-") or not data.rstrip().endswith(b"%%EOF"):
        raise SystemExit("Invalid PDF envelope")
    print(next((line for line in log.splitlines() if "Output written on " in line), name))
    print(hashlib.sha256(data).hexdigest(), target.name)
    if args.install:
        shutil.copyfile(pdf, target)
    if args.check_bytes and data != target.read_bytes():
        raise SystemExit("PDF differs. Check the engine, fonts and package versions.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--install", action="store_true", help="replace the release PDF")
    mode.add_argument("--check-bytes", action="store_true", help="require identical PDFs")
    args = ap.parse_args()
    env = dict(os.environ, SOURCE_DATE_EPOCH="1797292800", FORCE_SOURCE_DATE="1",
               TZ="UTC")
    version = subprocess.check_output(["pdflatex", "--version"], env=env)
    print(version.decode(errors="replace").splitlines()[0])
    build(PAPER, args, env)


if __name__ == "__main__":
    main()
