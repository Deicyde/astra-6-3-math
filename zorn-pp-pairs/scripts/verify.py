"""Check the release files, TeX references and local links. No mathematical inference is tested."""

from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
TEX = "manuscript/zorn-pp-pairs.tex"
PDF = "manuscript/zorn-pp-pairs.pdf"
CLAIMS = "verification/CLAIMS.md"
MANIFEST = "SHA256SUMS"
PAYLOAD = sorted({
    ".gitattributes", ".gitignore", "PROJECT.md", "README.md", TEX, PDF,
    CLAIMS, "verification/FINDINGS.md", "verification/RELEASE.md",
    "verification/SOURCES.md", "scripts/build.py", "scripts/verify.py",
    "scripts/negative_test.py",
})


def require(value, problem):
    if not value:
        raise SystemExit(problem)


def verify_payload():
    entries = {}
    for file in PAYLOAD + [MANIFEST]:
        path = ROOT / file
        require(path.is_file() and path.resolve() == path, "Missing or indirect file " + file)
        if file != MANIFEST:
            entries[file] = sha256(path.read_bytes()).hexdigest()
    expected = "".join(f"{entries[name]}  {name}\n" for name in PAYLOAD).encode("ascii")
    require((ROOT / MANIFEST).read_bytes() == expected, "SHA-256 manifest mismatch")
    print("Matched", len(entries), "SHA-256 digests.")
    if (ROOT.parent / ".git").exists():
        tracked = subprocess.check_output(
            ["git", "ls-files", "-z", "--", "."], cwd=ROOT
        ).decode("utf-8").rstrip("\0").split("\0")
        require(set(tracked) == set(PAYLOAD + [MANIFEST]), "Git inventory mismatch")
        print("Tracked project inventory matches.")
    return entries


def verify_links():
    count = 0
    for file in PAYLOAD:
        if not file.endswith(".md"):
            continue
        page = ROOT / file
        for url in re.findall(r"\]\(([^)\s]+)\)", page.read_text(encoding="utf-8")):
            if url.startswith(("https://", "#")):
                continue
            target = (page.parent / url.split("#", 1)[0]).resolve()
            require(target.is_relative_to(ROOT), "External path " + url)
            rel = target.relative_to(ROOT).as_posix()
            require(rel in PAYLOAD or rel == MANIFEST, "Unlisted link " + rel)
            count += 1
    print("Resolved", count, "local file links.")


def verify_paper(digests):
    data = (ROOT / PDF).read_bytes()
    require(data.startswith(b"%PDF-") and data.rstrip().endswith(b"%%EOF"),
            "Bad PDF envelope")
    tex = (ROOT / TEX).read_text(encoding="utf-8")
    labels = re.findall(r"\\label\{([^}]+)\}", tex)
    refs = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", tex)
    require(len(labels) == len(set(labels)), "Duplicate label")
    require(not set(refs).difference(labels), "Unresolved cross-reference")
    claims = (ROOT / CLAIMS).read_text(encoding="utf-8")
    for name in (TEX, PDF):
        require(digests[name] in claims, "Inventory does not identify " + name)
    for label in labels:
        require(label in claims, "Label absent from inventory " + label)
    print("Checked the PDF envelope, manuscript digests,", len(labels),
          "labels and", len(refs), "references.")


if __name__ == "__main__":
    if len(sys.argv) > 1:
        raise SystemExit("Usage: python scripts/verify.py")
    files = verify_payload()
    verify_links()
    verify_paper(files)
