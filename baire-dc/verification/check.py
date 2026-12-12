"""Check the tagged release. No mathematical claim is decided by this program."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
BASE = "Baire_property_and_dependent_choice"
PAPER = ROOT / "manuscript"
TEX = PAPER / (BASE + ".tex")
PDF = PAPER / (BASE + ".pdf")


def check(condition, reason):
    if not condition:
        raise SystemExit(reason)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def integrity():
    entries = {}
    for line in (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        h, f = line.split("  ", 1)
        p = (ROOT / f).resolve()
        check(ROOT in p.parents and p not in entries, "invalid manifest entry")
        check(p.is_file() and digest(p) == h, "checksum mismatch: " + f)
        entries[p] = h
    for path in (PDF, TEX, ROOT / ".gitattributes", ROOT / "PROJECT.md", ROOT / "README.md",
                 Path(__file__).resolve(),
                 ROOT / "verification/CLAIMS.md", ROOT / "verification/FINDINGS.md",
                 ROOT / "verification/SOURCES.md", ROOT / "verification/RELEASE.md"):
        check(path in entries, "missing manifest entry: " + str(path))
    print("SHA256SUMS OK for", len(entries), "files")


def structural():
    src = TEX.read_text(encoding="utf-8")
    labels = re.findall(r"\\label\{([^}]+)\}", src)
    refs = set(re.findall(r"\\(?:eqref|ref)\{([^}]+)\}", src))
    cited = set(re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", src))
    bibliography = set(re.findall(r"\\bibitem\{([^}]+)\}", src))
    check(len(labels) == len(set(labels)) == 54, "label count or duplication")
    check(refs <= set(labels), "unresolved internal reference")
    check(cited == bibliography == {"S", "JS", "RS", "R"}, "citation mismatch")
    print("TeX OK for 54 distinct labels and four bibliography keys")


def run(cmd, cwd):
    proc = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        print(proc.stdout.decode(errors="replace")[-3000:])
        raise SystemExit("failed: " + cmd[0])


def supplement(tree, directory):
    """For an offline Tectonic cache missing AMS and some font sizes."""
    shutil.copyfile(tree / "tex/latex/amscls/amsart.cls", directory / "amsart.cls")
    pattern = re.compile(r"(?:cm(?:bx|mi|r|sy)[579]|cmex[789])\.(?:tfm|pfb)"
                         r"|lmroman(?:9|10|12)-(?:bolditalic|italic|bold|regular)\.otf"
                         r"|lmromancaps10-regular\.otf")
    for folder in ("tfm/public/cm", "type1/public/amsfonts/cm",
                   "tfm/public/amsfonts/cmextra", "type1/public/amsfonts/cmextra",
                   "opentype/public/lm"):
        for src in (tree / "fonts" / folder).glob("*"):
            if pattern.fullmatch(src.name):
                shutil.copyfile(src, directory / src.name)


def rebuild(args):
    with tempfile.TemporaryDirectory() as name:
        work = Path(name)
        shutil.copyfile(TEX, work / TEX.name)
        if args.tex_tree:
            supplement(Path(args.tex_tree), work)
        cmd = ["tectonic", "--untrusted", "--keep-logs"]
        if args.offline:
            cmd.append("-C")
        run(cmd + [TEX.name], work)
        log = (work / (BASE + ".log")).read_text(encoding="utf-8", errors="replace")
        for signal in ("Missing character:", "Overfull ", "undefined references",
                       "multiply defined", "undefined citations", "LaTeX Warning:"):
            check(signal not in log, "inspect TeX log: " + signal)
        print("TeX rebuild OK")
        for src, prefix in ((PDF, "published"), (work / PDF.name, "rebuilt")):
            run(["pdftoppm", "-scale-to", "1200", str(src), prefix], work)
        def pages(prefix):
            files = sorted(work.glob(prefix + "-*.ppm"))
            check(len(files) == 17, "expected 17 pages for " + prefix)
            return [digest(f) for f in files]
        check(pages("published") == pages("rebuilt"), "page images differ, inspect TeX environment")
        print("All 17 PPM page images agree at -scale-to 1200")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", action="store_true")
    parser.add_argument("--offline", action="store_true")
    parser.add_argument("--tex-tree", help="optional path to an installed MiKTeX tree")
    args = parser.parse_args()
    integrity()
    structural()
    if args.rebuild:
        rebuild(args)
