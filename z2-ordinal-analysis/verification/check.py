"""Verify the released inventory. This is not a checker for the mathematical proof.

Run with Python 3.12. The default needs no external packages. --rebuild also
requires pdflatex and pdftoppm. For actual Lean builds, see COMPUTATIONS.md.
"""
from __future__ import annotations

import argparse
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "verification/lean"
OK = {"propext", "Quot.sound", "Classical.choice"}
VERSIONS = {"Pivot": (195, 123), "Ordinal": (73, 10)}


def require(test, message):
    if not test:
        raise ValueError(message)


def sha(data):
    return sha256(data).hexdigest()


def verify_manifest(root):
    paths = set()
    for p in root.rglob("*"):
        rel = p.relative_to(root)
        if ".git" in rel.parts or "__pycache__" in rel.parts:
            continue
        require(not p.is_symlink(), f"unexpected link {rel}")
        if p.is_file() and rel.as_posix() != "SHA256SUMS":
            paths.add(rel.as_posix())
    rows = (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    seen = set()
    for row in rows:
        m = re.fullmatch(r"([a-f0-9]{64})  (.+)", row)
        require(m is not None, "invalid manifest record")
        name = m[2]
        require(name in paths and name not in seen, "unexpected or repeated manifest path " + name)
        require(sha((root / name).read_bytes()) == m[1], "checksum mismatch in " + name)
        seen.add(name)
    require(seen == paths, "missing hashes for " + str(sorted(paths - seen)))
    return len(rows)


def tex_check(tex):
    # Deliberately scoped to the commands and literal identifiers of this article.
    labels = re.findall(r"\\label\{([^}]+)\}", tex)
    refs = re.findall(r"\\(?:eqref|ref|pageref)\{([^}]+)\}", tex)
    refs += re.findall(r"\\hyperref\[([^\]]+)\]", tex)
    keys = re.findall(r"\\bibitem\{([^}]+)\}", tex)
    used = {x for group in re.findall(r"\\cite(?:\[[^]]+\])?\{([^}]+)\}", tex)
            for x in group.split(",")}
    require(len(labels) == len(set(labels)), "non-unique TeX label")
    require(set(refs) <= set(labels), "missing TeX label " + str(set(refs) - set(labels)))
    require(len(keys) == len(set(keys)) and set(keys) == used, "citation key mismatch")
    require(len(re.findall(r"^\\section\{", tex, re.M)) == 33, "expected 31 sections and 2 appendices")
    require(r"\title[An ordinal analysis of $Z_2$]" in tex, "wrong manuscript title")
    require(tex.rstrip().endswith(r"\end{document}"), "truncated manuscript")
    return len(labels), len(keys)


def verify_records(tex):
    """Check literal relative links, current file hashes and the entry ranges."""
    chapters = tex.splitlines()
    targets = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*")}
    verify = ROOT / "verification"
    for filename, prefix, end in (("CLAIMS", "C", 51), ("SOURCES", "S", 9),
                                  ("COMPUTATIONS", "E", 6), ("FINDINGS", "F", 19)):
        body = (verify / (filename + ".md")).read_text(encoding="utf-8")
        ids = re.findall(r"^(?:## |\*\*)(" + prefix + r"\d\d) ·", body, re.M)
        require(ids == [f"{prefix}{i:02}" for i in range(1, end+1)], "entry list of " + filename)
    release = (verify / "RELEASE.md").read_text(encoding="utf-8")
    for ext in ["tex", "pdf"]:
        h = sha((ROOT / "manuscript" / ("Z2." + ext)).read_bytes())
        require(h in release, "release digest of " + ext)
    links = 0
    for doc in ROOT.rglob("*.md"):
        body = doc.read_text(encoding="utf-8")
        for value in re.findall(r"\]\((?!https?://)([^)]+)\)", body):
            path, _, anchor = value.partition("#")
            p = (doc.parent / path).resolve().relative_to(ROOT)
            require(p.as_posix() in targets, "missing local target " + path)
            if anchor:
                require(p.as_posix() == "manuscript/Z2.tex" and re.fullmatch(r"L[0-9]+", anchor),
                        "unexpected anchor " + anchor)
                line = int(anchor[1:])
                require(1 <= line <= len(chapters) and chapters[line - 1].startswith(r"\section{"),
                        "section link out of date at " + value)
            links += 1
    print("Record identifiers, manuscript hashes and", links, "local links OK")


def axiom_check(data, names):
    require(not re.search(r"(?i)sorryAx|admitAx|error:|warning:|declaration uses .sorry.", data),
            "diagnostic in saved transcript")
    records = re.findall(
        r"^'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)\s*$",
        data, re.M)
    require(Counter(n for n, _ in records) == Counter(names), "missing or extra axiom report")
    for n, raw in records:
        unknown = {x.strip() for x in raw.split(",") if x.strip()} - OK
        require(not unknown, f"unexpected axioms for {n} {unknown}")


def log_blocks(s):
    out = {}
    parts = re.split(r"^\[([\w.]+)\]\n", s, flags=re.M)
    require(parts[0] == "", "unmarked log output")
    for m, b in zip(parts[1::2], parts[2::2]):
        require(m not in out, "duplicate log block")
        out[m] = b
    return out


def verify_lean(kind):
    rp = runpy.run_path(str(LEAN / "replay.py"))
    ev = LEAN / "evidence"
    files = rp["modules"](kind)
    names = rp["names"](files)
    require((len(files), len(names)) == VERSIONS[kind], "unexpected local proof inventory")
    with (ev / f"{kind}-modules.tsv").open(encoding="utf-8", newline="") as stream:
        table = list(csv.DictReader(stream, delimiter="\t"))
    require([r["module"] for r in table] == list(files), "wrong local dependency order")
    logs = (ev / f"{kind}-logs.txt").read_text(encoding="utf-8")
    blocks = log_blocks(logs)
    require(set(blocks) <= set(files), "unexpected module in logs")
    for r in table:
        m = r["module"]
        src = files[m]
        require(r["source"] == src.relative_to(LEAN).as_posix(), "wrong source for " + m)
        require(r["sha256_lf"] == rp["UP"]["digest"](src), "source mismatch for " + m)
        b = blocks.get(m, "").encode("utf-8")
        require(sha(b) == r["log_sha256_lf"], "log mismatch for " + m)
        rp["CORE"]["audit"](src.parent, m, b)
    axiom_check(logs, names)
    s = (ev / f"{kind}-statements.txt").read_text(encoding="utf-8")
    allnames = sorted(set(names + rp["EXTRA"][kind]))
    axiom_check(s, allnames)
    for n in allnames:
        require(re.search(r"^" + re.escape(n) + r"(?:\s|:)", s, re.M), "missing type of " + n)
    aggregate = rp["assembly"](kind, files).encode("utf-8")
    inv = "ProofInventory" + kind
    result = (ev / f"{kind}-kernel.txt").read_text(encoding="utf-8")
    require(result.splitlines() == [
        "module " + inv, "command leanchecker --fresh " + inv,
        "Lean revision " + rp["VERSIONS"][kind], "aggregate source SHA-256 (LF) " + sha(aggregate),
        "exit 0", "combined output SHA-256 " + sha(b"")], "kernel record mismatch")
    print(kind, "inventory OK,", len(files), "modules,", len(names), "local reports,",
          len(allnames), "aggregate reports")


def verify_pins():
    with (LEAN / "evidence/upstream-sources.tsv").open(encoding="utf-8", newline="") as stream:
        table = list(csv.DictReader(stream, delimiter="\t"))
    require(all(re.fullmatch(r"[a-f0-9]{64}", row["sha256_lf"]) for row in table), "bad upstream hash")
    libs = [row for row in table if row["module"] != "-"]
    require(len({row["module"] for row in libs}) == 455 and
            Counter(r["project"] for r in libs) == {"z2_eq_bm4": 216, "bms-bounds": 239},
            "unexpected upstream closure")
    got = {row["module"]: row["sha256_lf"] for row in libs}
    require({"Forest", "RowLimit", "Z2BM4.Equality"} <= set(got), "missing upstream root")
    require(got["Z2BM4.Source.Foundation.BMS.Reference"] ==
            sha((LEAN / "Pivot/BM4Reference.lean").read_bytes()), "BM4 source disagreement")
    logs = (LEAN / "evidence/upstream-logs.txt").read_text(encoding="utf-8")
    blocks = log_blocks(logs)
    require(set(blocks) <= set(got) and len(blocks) == 134, "upstream log module mismatch")
    lines = [line for s in blocks.values() for line in s.splitlines()]
    names = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend)", logs, re.M)
    require(len(lines) == len(names) == len(set(names)) == 243, "upstream log count mismatch")
    require("BMSBounds.pto_eq_next_row" in names, "missing upstream equality report")
    axiom_check(logs, names)
    print("Upstream inventory OK, 455 module pins, 243 reports. Rebuilding checks source contents.")


def fail_test(f, msg):
    try:
        f()
    except (ValueError, AssertionError) as exc:
        require(msg in str(exc), "unexpected failure " + str(exc))
        return
    raise ValueError("invalid test case accepted for " + msg)


def test_rejections():
    # The examples go through the actual checks, with one unaltered positive control.
    core = runpy.run_path(str(LEAN / "Pivot/check.py"))
    with TemporaryDirectory(prefix="check-tests-") as d:
        base = Path(d)
        p = base / "Example.lean"
        p.write_bytes(b"#print axioms T\n")
        mf = base / "SHA256SUMS"
        record = sha(p.read_bytes()) + "  Example.lean\n"
        mf.write_text(record, encoding="ascii")
        verify_manifest(base)
        p.write_bytes(p.read_bytes() + b"\n")
        fail_test(lambda: verify_manifest(base), "checksum mismatch")
        p.write_bytes(b"#print axioms T\n")
        mf.write_text(record + record, encoding="ascii")
        fail_test(lambda: verify_manifest(base), "repeated manifest path")
        p.rename(base / "BM4Reference.lean")
        fail_test(lambda: core["ordering"](base), "differs from the pinned reference")
        (base / "BM4Reference.lean").rename(p)
        control = "'T' depends on axioms: [propext]\n"
        bad = control.replace("propext", "UnauthorizedTestAxiom")
        run = lambda data: core["audit"](base, "Example", data.encode("utf-8"))
        run(control)
        fail_test(lambda: run(bad), "Unexpected axioms")
        fail_test(lambda: run(""), "No axiom record")
        fail_test(lambda: run(control.replace("propext", "sorryAx")), "Lean diagnostics")
        axiom_check(control, ["T"])
        fail_test(lambda: axiom_check(bad, ["T"]), "unexpected axioms")
        fail_test(lambda: axiom_check(control + bad, ["T"]), "extra axiom report")
    paper = (ROOT / "manuscript/Z2.tex").read_text(encoding="utf-8")
    fail_test(lambda: tex_check(paper.replace(r"\label{graphs}", "", 1)), "missing TeX label")
    print("All nine rejection tests and the positive controls passed.")


def compare_pages(released, built, tmp):
    hashes = []
    for i, path in enumerate([released, built]):
        prefix = "page" + str(i)
        subprocess.run(["pdftoppm", "-scale-to", "1200", str(path), prefix], cwd=tmp, check=True)
        frames = sorted(tmp.glob(prefix + "-*.ppm"), key=lambda x: int(x.stem.split("-")[-1]))
        require(len(frames) >= 1, "no output frames")
        hashes.append([sha(p.read_bytes()) for p in frames])
    require(len(hashes[0]) == len(hashes[1]), "page count mismatch")
    diff = [i + 1 for i, (a, b) in enumerate(zip(*hashes)) if a != b]
    require(not diff, "rendering differences on pages " + str(diff))
    print(len(hashes[0]), "page images agree at scale-to 1200.")
    print("SHA-256 of the ordered LF-terminated list of page hashes",
          sha(("\n".join(hashes[0]) + "\n").encode("ascii")))


def rebuild():
    # Use a clean source directory so no previous .aux or .out can be used.
    with TemporaryDirectory(prefix="paper-build-") as d:
        tmp = Path(d)
        shutil.copyfile(ROOT / "manuscript/Z2.tex", tmp / "Z2.tex")
        for _ in range(3):
            run = subprocess.run(["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                                  "-halt-on-error", "Z2.tex"], cwd=tmp,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if run.returncode:
                raise ValueError(run.stdout.decode(errors="replace")[-1700:])
        log = (tmp / "Z2.log").read_text(encoding="utf-8", errors="replace")
        # No figures are imported. MiKTeX's optional EPS converter reports that
        # shell access is disabled, as required by the command above.
        lines = [l for l in log.splitlines() if l !=
                 "Package epstopdf Warning: Shell escape feature is not enabled." and re.search(
            r"Overfull|Underfull|undefined references|Warning:|multiply defined|destination with the same", l)]
        require(not lines, "check TeX diagnostics " + repr(lines[:6]))
        print("TeX build OK after three passes.")
        compare_pages(ROOT / "manuscript/Z2.pdf", tmp / "Z2.pdf", tmp)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative", action="store_true", help="exercise nine invalid inputs")
    parser.add_argument("--rebuild", action="store_true", help="build and compare every rendered page")
    args = parser.parse_args()
    print("SHA256SUMS OK for", verify_manifest(ROOT), "files")
    tex = (ROOT / "manuscript/Z2.tex").read_text(encoding="utf-8")
    labels, refs = tex_check(tex)
    verify_records(tex)
    print("TeX OK for", labels, "labels and", refs, "bibliography entries")
    require((ROOT / "manuscript/Z2.pdf").read_bytes().startswith(b"%PDF-"), "wrong file type")
    for kind in VERSIONS:
        verify_lean(kind)
    verify_pins()
    if args.negative:
        test_rejections()
    if args.rebuild:
        rebuild()


if __name__ == "__main__":
    main()
