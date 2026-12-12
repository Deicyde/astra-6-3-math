"""Exercise the release checker on isolated copies, including deliberately bad inputs."""

from hashlib import sha256
from pathlib import Path
from runpy import run_path
from shutil import copyfile
from subprocess import run, PIPE, STDOUT
from sys import executable
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CHECK = "scripts/verify.py"
CONFIG = run_path(str(ROOT / CHECK))
FILES = CONFIG["PAYLOAD"]
MANIFEST = CONFIG["MANIFEST"]


def exercise(folder, expected):
    result = run([executable, CHECK], cwd=folder, stdout=PIPE, stderr=STDOUT, text=True)
    if expected is None:
        if result.returncode:
            raise SystemExit(result.stdout)
        print("Control copy accepted.")
    else:
        if not result.returncode or expected not in result.stdout:
            raise SystemExit("Unexpected result\n" + result.stdout)
        print("Expected rejection:", expected)


with TemporaryDirectory(prefix="check-pairs-") as temp:
    copy = Path(temp)
    for name in FILES + [MANIFEST]:
        (copy / name).parent.mkdir(parents=True, exist_ok=True)
        copyfile(ROOT / name, copy / name)
    exercise(copy, None)
    tex = copy / CONFIG["TEX"]
    tex.write_bytes(tex.read_bytes() + b"% deliberate change\n")
    exercise(copy, "SHA-256 manifest mismatch")
    copyfile(ROOT / CONFIG["TEX"], tex)
    doc = copy / "README.md"
    doc.write_bytes(doc.read_bytes() + b"\n[bad link](absent.md)\n")
    # Supply matching digests so this case actually reaches the link check.
    payload = "".join(sha256((copy / name).read_bytes()).hexdigest() + "  " + name + "\n"
                      for name in FILES)
    (copy / MANIFEST).write_bytes(payload.encode("ascii"))
    exercise(copy, "Unlisted link absent.md")
