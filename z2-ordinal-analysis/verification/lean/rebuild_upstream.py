"""Rebuild the two pinned proof projects, using only their third-party dependencies.

No download is performed. Prepare the finite-row sources first as described in
the release. Use a new directory. Only that directory is written. The input
pin table contains hashes of text with CRLF normalized to LF.
"""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

BASE = Path(__file__).resolve().parent
PIN = BASE / "evidence" / "upstream-sources.tsv"
GOALS = ("Z2BM4.Equality", "RowLimit", "Forest")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
RC1 = "62eed1db4d67327ec8120be05f1a1b0847d74561"
GOUCHER = "fd800eccc0d345f9d23dddbe86781d92c0de86b0"
ROWS = "837d7d02f96a1955b1a72ae97658fa267fb45a3b"


def digest(path):
    return sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def catalog(rows, packages):
    g = packages / "z2_eq_bm4"
    items = {}
    for root, project, files in [
        (g, "z2_eq_bm4", [g / "Z2BM4.lean", *(g / "Z2BM4").rglob("*.lean")]),
        (rows, "bms-bounds", (p for p in rows.rglob("*.lean")
                             if ".lake" not in p.relative_to(rows).parts)),
    ]:
        for p in files:
            modroot = rows / "Upper" if rows / "Upper" in p.parents else root
            module = ".".join(p.relative_to(modroot).with_suffix("").parts)
            if module in items:
                raise ValueError("Repeated module " + module)
            parts = p.read_text(encoding="utf-8-sig").splitlines()
            deps = []
            for line in parts:
                if not re.match(r"^\s*(?:public\s+)?import\b", line):
                    continue
                name = re.fullmatch(r"(?:public )?import (?:all )?([\w.]+)", line)
                if not name:
                    raise ValueError("Unrecognized import in " + module)
                deps.append(name[1])
            items[module] = (p, modroot, project, p.relative_to(root).as_posix(), deps)
    order, visiting = [], set()

    def add(m):
        if m in order:
            return
        if m in visiting:
            raise ValueError("Cyclic import " + m)
        if m not in items:
            if m.startswith(("Mathlib.", "Lean.", "Std.", "Init.", "Batteries.")) or m in {
                    "Init", "Std", "Lean", "Mathlib", "Batteries"}:
                return
            raise ValueError("Missing source " + m)
        visiting.add(m)
        for dep in items[m][-1]:
            add(dep)
        visiting.remove(m)
        order.append(m)

    for goal in GOALS:
        add(goal)
    return {m: items[m] for m in order}


def pin_text(rows, packages, items):
    lines = ["module\tproject\tpath\tsha256_lf"]
    for path in ("lake-manifest.json", "lakefile.toml", "lean-toolchain",
                 "Upper/prepare.py", "Upper/fork-edits.json"):
        lines.append("\t".join(("-", "bms-bounds", path, digest(rows / path))))
    for m, (p, _, project, rel, _) in items.items():
        lines.append("\t".join((m, project, rel, digest(p))))
    return "\n".join(lines) + "\n"


def libraries(rows, packages, check=True):
    libs = []
    entries = json.loads((rows / "lake-manifest.json").read_bytes())["packages"]
    for x in sorted(entries, key=lambda x: x["name"]):
        path = packages / x["name"]
        if check:
            rev = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"],
                                          text=True).strip()
            if rev != x["rev"]:
                raise ValueError("Revision mismatch for " + x["name"])
        if x["name"] == "z2_eq_bm4":
            if x["rev"] != GOUCHER:
                raise ValueError("Unexpected Goucher revision")
            continue
        lib = path / ".lake" / "build" / "lib" / "lean"
        if lib.is_dir():
            libs.append(lib)
    return libs


def audit_module(data, m):
    s = " ".join(data.decode("utf-8", errors="replace").split())
    if re.search(r"(?i)sorryAx|admitAx|error:|declaration uses .sorry.", s):
        raise ValueError("Diagnostics in " + m)
    for a in re.findall(r"depends on axioms:\s*\[([^\]]+)\]", s):
        if {x.strip() for x in a.split(",")} - ALLOWED:
            raise ValueError("Unexpected axiom in " + m)


def build(lean, out, libs, items, jobs):
    if out.exists() and any(out.iterdir()):
        raise FileExistsError("Use a new or empty output directory")
    out.mkdir(exist_ok=True, parents=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1",
               LEAN_PATH=os.pathsep.join(map(str, [out, *libs])))

    def compile_one(m):
        path, root, _, _, _ = items[m]
        obj = out / (m.replace(".", "/") + ".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        if shutil.disk_usage(out).free < 2_000_000_000:
            raise OSError("Low free space")
        args = [str(lean), "-j1", "--root=" + str(root), "-o", str(obj), str(path)]
        proc = subprocess.run(args, cwd=root, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, env=env)
        log = out / (m + ".log")
        log.write_bytes(proc.stdout)
        if proc.returncode or not obj.is_file() or not obj.stat().st_size:
            raise RuntimeError(f"{m} failed. Check {log}")
        audit_module(proc.stdout, m)

    todo = dict.fromkeys(items)
    done, active = set(), {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while todo or active:
            for m in list(todo):
                if len(active) >= jobs:
                    break
                if all(d in done or d not in items for d in items[m][-1]):
                    active[pool.submit(compile_one, m)] = m
                    del todo[m]
            if not active:
                raise ValueError("Stuck on dependencies")
            for task in wait(active, return_when=FIRST_COMPLETED)[0]:
                m = active.pop(task)
                task.result()
                done.add(m)
                print(f"{len(done)} / {len(items)}  {m}", flush=True)
    print("Rebuilt all", len(items), "project modules.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--rows", type=Path, required=True)
    ap.add_argument("--packages", type=Path, help="Default is the .lake/packages of --rows")
    ap.add_argument("--lean", type=Path, required=True)
    ap.add_argument("--build", type=Path, required=True)
    ap.add_argument("--jobs", type=int, default=1)
    args = ap.parse_args()
    rows = args.rows.resolve()
    packages = (args.packages or rows / ".lake/packages").resolve()
    lean = args.lean.resolve()
    if RC1 not in subprocess.check_output([str(lean), "--version"], text=True):
        raise ValueError("Use the pinned Lean 4.33.0-rc1 compiler")
    items = catalog(rows, packages)
    if PIN.read_text(encoding="utf-8") != pin_text(rows, packages, items):
        raise ValueError("Inputs differ from the pinned source list")
    libs = libraries(rows, packages)
    print(len(items), "modules in the dependency closure", flush=True)
    build(lean, args.build.resolve(), libs, items, args.jobs)


if __name__ == "__main__":
    main()
