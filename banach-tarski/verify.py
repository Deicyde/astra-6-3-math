"""Check release files and, optionally, rebuild the paper in an isolated directory."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PAPER = "five-piece-banach-tarski"
EXPECTED = {
    "README.md", "PROJECT.md", "VERIFICATION.md",
    "FINDINGS.md", "RELEASE.md", "verify.py", PAPER + ".tex", PAPER + ".pdf",
}


def check_digest(data, digest, name):
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"SHA-256 mismatch for {name}")


def check_files():
    manifest = (ROOT / "SHA256SUMS").read_text(encoding="ascii")
    todo = EXPECTED.copy()
    for line in manifest.splitlines():
        digest, sep, name = line.partition("  ")
        if not sep or not re.fullmatch("[a-f0-9]{64}", digest) or name not in todo:
            raise ValueError(f"Malformed, unexpected or duplicate row {line!r}")
        todo.remove(name)
        check_digest((ROOT / name).read_bytes(), digest, name)
    if todo:
        raise ValueError(f"Missing manifest entries {sorted(todo)}")
    print(f"PASS  SHA-256 matched all {len(EXPECTED)} release files")


def negative_test():
    source = (ROOT / (PAPER + ".tex")).read_bytes()
    try:
        check_digest(source + b"!", sha256(source).hexdigest(), "modified input")
    except ValueError:
        print("PASS  Rejected a one-byte alteration in memory")
    else:
        raise RuntimeError("Digest check accepted altered input")


def rebuild():
    tex = ROOT / (PAPER + ".tex")
    expected = (ROOT / (PAPER + ".pdf")).read_bytes()
    with tempfile.TemporaryDirectory(prefix="bt-paper-") as tmp:
        dest = Path(tmp)
        shutil.copyfile(tex, dest / tex.name)
        cmd = ["pdflatex", "-no-shell-escape", "-halt-on-error", "-file-line-error",
               "-interaction=nonstopmode", tex.name]
        for _ in range(3):
            run = subprocess.run(cmd, cwd=dest, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT)
            if run.returncode:
                raise RuntimeError(run.stdout.decode("utf-8", errors="replace")[-3000:])
        log = (dest / tex.with_suffix(".log").name).read_text(
            encoding="utf-8", errors="replace")
        print(log.splitlines()[0].split("  ")[0])
        if re.search(r"^(LaTeX Warning:|Overfull |Underfull |Missing character:|!)",
                     log, re.MULTILINE):
            raise RuntimeError("Unexpected diagnostic on the last LaTeX pass")
        pdf = (dest / tex.with_suffix(".pdf").name).read_bytes()
        print(f"Rebuilt PDF SHA-256  {sha256(pdf).hexdigest()}")
        if pdf != expected:
            raise RuntimeError("Different PDF bytes. Check the TeX versions in RELEASE.md.")
        print(f"PASS  Clean PDF rebuild matched all {len(pdf)} bytes")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", action="store_true", help="also run pdfLaTeX")
    args = parser.parse_args()
    check_files()
    negative_test()
    if args.rebuild:
        rebuild()
