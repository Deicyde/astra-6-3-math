"""Check the tracked release payload, manuscript references and finite bit tests."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "SHA256SUMS"
PAPER = "zermelo-ranks"
PAYLOAD = {
    ".gitattributes", ".gitignore", "README.md", "PROJECT.md",
    "scripts/build.py", "scripts/check-labels.js", "scripts/verify.py",
    "verification/CLAIMS.md", "verification/SOURCES.md",
    "verification/FOUNDATIONS.md", "verification/FINDINGS.md", "verification/RELEASE.md",
} | {f"manuscript/{PAPER}.{ext}" for ext in ("tex", "pdf")}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def check_document(path):
    if path.suffix == ".pdf":
        data = path.read_bytes()
        require(data.startswith(b"%PDF-") and data.rstrip().endswith(b"%%EOF"),
                f"Bad PDF envelope in {path.name}")
        return
    text = path.read_text(encoding="utf-8")
    if path.suffix == ".tex":
        labels = re.findall(r"\\label\{([^}]+)\}", text)
        refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", text))
        bib = set(re.findall(r"\\bibitem\{([^}]+)\}", text))
        cites = {s.strip() for group in re.findall(
            r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", text) for s in group.split(",")}
        require(len(set(labels)) == len(labels), f"Duplicate label in {path.name}")
        require(not refs.difference(labels), f"Unresolved labels in {path.name}")
        require(cites == bib, f"Citation inventory mismatch in {path.name}")
        print(f"{path.name}: {len(labels)} labels, {len(refs)} referenced, "
              f"{len(cites)} cited works")
    if path.suffix == ".md":
        for url in re.findall(r"\]\(([^)\s]+)\)", text):
            if url.startswith(("https://", "http://", "#")):
                continue
            item = (path.parent / url.split("#")[0]).resolve().relative_to(ROOT)
            require(item.as_posix() in PAYLOAD | {MANIFEST},
                    f"Unlisted local link in {path.name}: {url}")


def finite_checks():
    def run(*args):
        return subprocess.run(["node", "scripts/check-labels.js", *args],
                              cwd=ROOT, capture_output=True, text=True, check=False)

    good = run()
    expected = "Passed: 64 local, 512 composition, 16 swap and transfer assignments."
    require(good.returncode == 0 and good.stdout.strip() == expected,
            "The identity check failed.\n" + good.stderr)
    print(good.stdout.strip())
    bad = run("--negative-control")
    marker = 'top (5.5) failed at {"t":0,"a":0,"d":0,"e":1,"k":1,"u":0}'
    require(bad.returncode != 0 and marker in bad.stderr,
            "The negative control did not fail as expected.")
    print("Negative control rejected: " + marker)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write-manifest", action="store_true",
                    help="maintainers only: explicitly refresh SHA256SUMS")
    args = ap.parse_args()
    lines = []
    for name in sorted(PAYLOAD):
        path = ROOT / name
        require(path.is_file() and not path.is_symlink(), f"Missing release file: {name}")
        require(path.resolve().is_relative_to(ROOT), f"Outside release: {name}")
        lines.append(hashlib.sha256(path.read_bytes()).hexdigest() + "  " + name + "\n")
    raw = "".join(lines).encode("ascii")
    if args.write_manifest:
        (ROOT / MANIFEST).write_bytes(raw)
    require((ROOT / MANIFEST).read_bytes() == raw, "Release SHA-256 manifest mismatch.")
    print(f"SHA-256 verified for {len(lines)} files.")
    if (ROOT.parent / ".git").exists() or (ROOT / ".git").exists():
        tracked = set(subprocess.check_output(
            ["git", "ls-files", "-z", "--", "."], cwd=ROOT).decode().strip("\0").split("\0"))
        require(tracked == PAYLOAD | {MANIFEST}, "The Git inventory differs from the release.")
        print("All tracked project files accounted for.")
    for name in sorted(PAYLOAD):
        check_document(ROOT / name)
    finite_checks()


if __name__ == "__main__":
    main()
