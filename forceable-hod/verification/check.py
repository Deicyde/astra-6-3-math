#!/usr/bin/env python3
"""Validate this release, with optional negative tests and a page comparison.

This checks finite artifacts, syntax specific to this paper and dependency
bookkeeping. It does not check mathematical inferences or external publications.
"""

import argparse
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]
TEX = "manuscript/forceable-hod.tex"
PDF = "manuscript/forceable-hod.pdf"
CLAIMS = "verification/CLAIMS.md"
FILES = {
    ".gitattributes", "PROJECT.md", "README.md", TEX, PDF, CLAIMS,
    "verification/ARGUMENTS.md", "verification/FINDINGS.md",
    "verification/RELEASE.md", "verification/SOURCES.md", "verification/check.py",
}
MANIFEST = "SHA256SUMS"
TAG = "forceable-hod-v1.0.0"


class Failure(Exception):
    pass


def require(test, reason):
    if not test:
        raise Failure(reason)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(root, name):
    return (root / name).read_text(encoding="utf-8")


def checksums(root):
    entries = list(root.rglob("*"))
    require(not any(p.is_symlink() for p in entries), "unexpected symbolic link")
    files = {p.relative_to(root).as_posix() for p in entries if p.is_file()}
    require(files == FILES | {MANIFEST},
            f"unexpected or missing files: {sorted(files ^ (FILES | {MANIFEST}))}")
    recorded = {}
    for line in read(root, MANIFEST).splitlines():
        match = re.fullmatch(r"([a-f0-9]{64})  (.+)", line)
        require(match, "malformed checksum line")
        value, name = match.groups()
        require(name in FILES and name not in recorded, f"bad manifest entry: {name}")
        recorded[name] = value
    require(set(recorded) == FILES, "incomplete manifest")
    for name, value in recorded.items():
        require(digest(root / name) == value, f"checksum mismatch: {name}")
    for doc in ("verification/FINDINGS.md", "verification/RELEASE.md"):
        data = read(root, doc)
        for name in (TEX, PDF):
            require(recorded[name] in data, f"{doc} does not identify {name}")
    require(TAG in read(root, "verification/RELEASE.md"), "release tag missing")
    require((root / PDF).read_bytes().startswith(b"%PDF-"), "bad PDF header")


def markup(root):
    for name in sorted(FILES):
        if not name.endswith(".md"):
            continue
        data = read(root, name)
        in_code = False
        for n, line in enumerate(data.splitlines(), 1):
            if line.startswith("```"):
                in_code = not in_code
                continue
            if in_code:
                continue
            require(line.count("`") % 2 == 0, f"unpaired code delimiter: {name}:{n}")
            for link in re.findall(r"\]\(([^)\s]+)\)", line):
                if link.startswith(("https://", "http://", "#")):
                    continue
                target = ((root / name).parent / link.partition("#")[0]).resolve()
                require(target.is_relative_to(root) and target.is_file(),
                        f"bad local link: {name}:{n} {link}")
        require(not in_code, f"unclosed code block in {name}")


def latex(root):
    source = read(root, TEX)
    lines = source.splitlines()
    require(len(lines) == 3768, "unexpected TeX line count")
    # This source has a single comment, occupying the first line.
    require(lines[0].startswith("%") and source.count("%") == 1, "check TeX comments")
    labels = re.findall(r"\\label\{([^}]+)\}", source)
    refs = re.findall(r"\\(?:eqref|ref)\{([^}]+)\}", source)
    bib = re.findall(r"\\bibitem\{([^}]+)\}", source)
    cites = re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}", source)
    keys = {k.strip() for group in cites for k in group.split(",")}
    require(len(labels) == len(set(labels)) == 83, "duplicate or missing label")
    require(len(refs) == 213 and set(refs) <= set(labels), "unresolved TeX reference")
    require(len(bib) == len(set(bib)) == 8 and set(bib) == keys, "citation mismatch")
    require(not re.search(r"\\(?:input|include|bibliography)\s*\{", source),
            "unexpected source dependency")
    print(f"TeX: {len(lines)} lines, {len(labels)} labels, {len(refs)} references, "
          f"{len(cites)} citations, {len(bib)} bibliography entries")
    return len(lines)


def inventory(root, nlines):
    def extract(file, pattern, expected):
        found = re.findall(pattern, read(root, "verification/" + file), flags=re.M)
        require(found == expected, f"missing, repeated or out-of-order IDs in {file}")
        return set(found)

    def numbers(prefix, count):
        return [f"{prefix}{i:02}" for i in range(1, count + 1)]

    sources = extract("SOURCES.md", r"^\*\*(S\d\d) · ", numbers("S", 18))
    args = extract("ARGUMENTS.md", r"^## (A\d) · ", [f"A{i}" for i in range(1, 7)])
    extract("FINDINGS.md", r"^### (F\d\d) · ", numbers("F", 22))
    extract("FINDINGS.md", r"^\| (E\d\d) \| ", numbers("E", 29))
    ids = numbers("C", 49)
    extract("CLAIMS.md", r"^### (C\d\d) · ", ids)
    blocks = read(root, CLAIMS).split("\n### ")[1:]
    seen = sources | args
    used = set()
    links = 0
    claimed = {}
    inverse = {c: set() for c in ids}
    for cid, body in zip(ids, blocks, strict=True):
        fields = body.splitlines()[2].split(" · ")
        require(len(fields) == 3 and fields[1].startswith("Inputs "), f"bad row: {cid}")
        for loc in fields[0].split(", "):
            match = re.fullmatch(
                r"\[L(\d+)–(\d+)\]\(\.\./manuscript/forceable-hod\.tex#L\1-L\2\)", loc)
            require(match and 1 <= int(match[1]) <= int(match[2]) <= nlines,
                    f"bad TeX link in {cid}: {loc}")
            links += 1
        inputs = fields[1][7:].split(", ")
        require(len(set(inputs)) == len(inputs), f"duplicate input: {cid}")
        for item in inputs:
            require(item in seen, f"unknown or forward input in {cid}: {item}")
            used.add(item)
            if item in inverse:
                inverse[item].add(cid)
        seen.add(cid)
        if fields[2] == "Final conclusion":
            claimed[cid] = set()
        else:
            require(fields[2].startswith("Used in "), f"bad consumers: {cid}")
            consumers = fields[2][8:].split(", ")
            require(len(set(consumers)) == len(consumers), f"duplicate consumer: {cid}")
            claimed[cid] = set(consumers)
    for cid in ids:
        require(claimed[cid] == inverse[cid], f"consumer mismatch: {cid}")
    require((sources | args) <= used, "unreferenced source or argument")
    print(f"Inventory: {len(ids)} claims, {sum(map(len, inverse.values()))} claim edges, "
          f"{links} source ranges, 18 source entries, 6 supplements, 22 findings")


def negative_tests(root):
    def expect_failure(operation, expected):
        try:
            operation()
        except Failure as exc:
            require(str(exc) == expected, f"wrong rejection: {exc}")
            return
        raise Failure(f"invalid input accepted: {expected}")

    with TemporaryDirectory() as temp:
        copy = Path(temp).resolve() / "release"
        shutil.copytree(root, copy)
        with (copy / TEX).open("ab") as stream:
            stream.write(b"%")
        expect_failure(lambda: checksums(copy), "checksum mismatch: " + TEX)
        # Test the graph function separately, without relying on a hash failure.
        ledger = read(root, CLAIMS).replace(" · Inputs S01,", " · Inputs C49,", 1)
        (copy / CLAIMS).write_text(ledger, encoding="utf-8")
        expect_failure(lambda: inventory(copy, 3768), "unknown or forward input in C01: C49")
    print("Negative tests: changed TeX and a forward dependency both rejected")


def run(command, directory):
    result = subprocess.run(command, cwd=directory, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, check=False)
    log = result.stdout.decode("utf-8", errors="replace")
    require(result.returncode == 0, f"{command[0]} failed:\n{log[-2300:]}")
    return log


def rebuild(root):
    with TemporaryDirectory() as temp:
        work = Path(temp)
        tex = shutil.copyfile(root / TEX, work / Path(TEX).name)
        engine = run(["pdflatex", "--version"], work)
        poppler = run(["pdftoppm", "-v"], work)
        print(engine.splitlines()[0])
        print(poppler.splitlines()[0])
        command = ["pdflatex"]
        if "miktex" in engine.lower():
            command.append("--disable-installer")
        command.extend(["-no-shell-escape", "-interaction=nonstopmode",
                        "-halt-on-error", tex.name])
        for _ in range(2):
            run(command, work)
        log = tex.with_suffix(".log").read_text(encoding="utf-8", errors="replace")
        bad = re.findall(
            r"^(?:Overfull|LaTeX Warning:|! |Missing character|Package hyperref Warning"
            r"|.*duplicate ignored|.*undefined references|.*multiply defined).*", log, re.M)
        require(not bad, "second pass diagnostics: " + repr(bad))
        print("pdfLaTeX: two passes, " + str(log.count("Underfull")) +
              " underfull boxes, font expansion warnings: " +
              str(log.count("pdfTeX warning (font expansion)")))

        def render(pdf, name):
            run(["pdftoppm", "-scale-to", "1200", str(pdf), name], work)
            pages = {}
            for ppm in work.glob(name + "-*.ppm"):
                page = int(ppm.stem.rsplit("-", 1)[1])
                require(page not in pages and ppm.stat().st_size > 1000, "bad PPM output")
                pages[page] = digest(ppm)
                ppm.unlink()
            require(sorted(pages) == list(range(1, 46)), "expected pages 1 through 45")
            return pages

        archived = render(root / PDF, "archive")
        built = render(tex.with_suffix(".pdf"), "build")
        unequal = [p for p in sorted(archived) if archived[p] != built[p]]
        require(not unequal, f"different rendered pages: {unequal}")
        print("Render: 45/45 identical PPM pages at 1200 pixels on the long side")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative-test", action="store_true", help="test invalid copies")
    parser.add_argument("--rebuild", action="store_true", help="requires pdfLaTeX and pdftoppm")
    options = parser.parse_args()
    print("Python", sys.version.split()[0])
    checksums(ROOT)
    markup(ROOT)
    print(f"Package: {len(FILES)} checksums and local file links OK")
    nlines = latex(ROOT)
    inventory(ROOT, nlines)
    if options.negative_test:
        negative_tests(ROOT)
    if options.rebuild:
        rebuild(ROOT)
    print("Artifact checks passed")


if __name__ == "__main__":
    try:
        main()
    except (Failure, OSError, ValueError) as exc:
        sys.exit(str(exc))
