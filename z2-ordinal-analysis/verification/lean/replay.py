"""Replay a complete local build in one Lean environment.

Writes only to a build directory. The evidence in this release is the output of
the local builds plus these aggregate checks. An evidence comparison never
takes the place of running Lean on all inputs.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PIVOT = HERE / "Pivot"
ORDINAL = HERE / "Ordinal"
EVIDENCE = HERE / "evidence"
CORE = runpy.run_path(str(PIVOT / "check.py"))
ADAPTER = runpy.run_path(str(ORDINAL / "check.py"))
UP = runpy.run_path(str(HERE / "rebuild_upstream.py"))
VERSIONS = {"Pivot": "d8b18978322de05a8f3dba51ef03cf5461676c17", "Ordinal": UP["RC1"]}
EXTRA = {"Pivot": ["FiniteCopy.Proof.extract_result", "FiniteCopy.Proof.height_barrier"],
         "Ordinal": ["Z2BM4.z2_eq_bm4", "BMSBounds.pto_eq_next_row"]}


def modules(kind):
    if kind == "Pivot":
        order, _ = CORE["ordering"](PIVOT)
        return {m: PIVOT / (m + ".lean") for m in order}
    order, _, files, _ = ADAPTER["dependencies"](ORDINAL, PIVOT, [])
    return {m: files[m] for m in order}


def names(files):
    return [n for p in files.values() for n in
            re.findall(r"^#print axioms (\S+)", p.read_text(encoding="utf-8"), re.M)]


def obj(build, m):
    return build / (m.replace(".", "/") + ".olean")


def assembly(kind, files):
    imports = ["import " + m for m in files]
    decls = sorted(set(names(files) + EXTRA[kind]))
    return "\n".join([*imports, "",
                      *["#check " + n for n in decls],
                      *["#print axioms " + n for n in decls]]) + "\n"


def build_data(kind, files, build):
    lines = ["module\tsource\tsha256_lf\tlog_sha256_lf"]
    report = []
    for m, src in files.items():
        data = (build / (m + ".log")).read_bytes().replace(b"\r\n", b"\n")
        CORE["audit"](src.parent, m, data)
        if not obj(build, m).stat().st_size:
            raise ValueError("Empty build for " + m)
        if data:
            report.extend(["[" + m + "]", data.decode("utf-8").rstrip("\n")])
        lines.append("\t".join([m, src.relative_to(HERE).as_posix(), UP["digest"](src),
                                sha256(data).hexdigest()]))
    return {kind + "-modules.tsv": "\n".join(lines) + "\n",
            kind + "-logs.txt": "\n".join(report) + "\n"}


def review_strings(results, target, compare):
    for fname, s in results.items():
        if re.search(r"[A-Za-z]:[/\\]|/home/|/Users/|(?i:warning:|error:|sorryAx)", s):
            raise ValueError("Unexpected diagnostic or path in " + fname)
        (target / fname).write_text(s, encoding="utf-8", newline="\n")
        if compare and (EVIDENCE / fname).read_text(encoding="utf-8") != s:
            raise ValueError("Review difference from released transcript in " + fname)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("kind", choices=sorted(VERSIONS))
    ap.add_argument("--lean", type=Path, required=True, help="Path to the actual Lean compiler")
    ap.add_argument("--build", type=Path, required=True, help="Completed local build")
    ap.add_argument("--rows", type=Path, help="Prepared finite-row sources")
    ap.add_argument("--packages", type=Path)
    ap.add_argument("--upstream", type=Path, help="Output of rebuild_upstream.py")
    ap.add_argument("--compare", action="store_true", help="Additionally compare release reports")
    args = ap.parse_args()
    kind = args.kind
    build = args.build.resolve()
    lean = args.lean.resolve()
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    if VERSIONS[kind] not in version:
        raise ValueError("Lean revision mismatch")
    print(version, flush=True)
    kc = lean.with_name("leanchecker" + lean.suffix)
    files = modules(kind)
    reports = build_data(kind, files, build)
    libs = [build]
    if kind == "Ordinal":
        if not args.rows:
            ap.error("--rows is required for Ordinal")
        rows = args.rows.resolve()
        packages = (args.packages or rows / ".lake/packages").resolve()
        upstream = (args.upstream or rows / ".lake/build/lib/lean").resolve()
        inputs = UP["catalog"](rows, packages)
        if UP["PIN"].read_text(encoding="utf-8") != UP["pin_text"](rows, packages, inputs):
            raise ValueError("Changed upstream input")
        for m in inputs:
            location = upstream
            if not args.upstream and m.startswith("Z2BM4."):
                location = packages / "z2_eq_bm4/.lake/build/lib/lean"
            if not obj(location, m).stat().st_size:
                raise ValueError("Missing upstream object " + m)
        libs += [upstream, *UP["libraries"](rows, packages)]
        if not args.upstream:
            libs.append(packages / "z2_eq_bm4/.lake/build/lib/lean")
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str, libs)))
    m = "ProofInventory" + kind
    s = assembly(kind, files)
    src = build / (m + ".lean")
    src.write_text(s, encoding="utf-8", newline="\n")
    proc = subprocess.run([str(lean), "-j1", "-o", m + ".olean", m + ".lean"],
                          cwd=build, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = build / (m + ".log")
    log.write_bytes(proc.stdout)
    if proc.returncode:
        raise RuntimeError(f"Failed to import {kind}. See {log}")
    CORE["audit"](build, m, proc.stdout)
    reports[kind + "-statements.txt"] = proc.stdout.decode("utf-8").replace("\r\n", "\n")
    print("Checked", len(files), "modules and", len(names(files)), "local reports.", flush=True)
    ck = subprocess.run([str(kc), "--fresh", m], cwd=build, env=env,
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (build / ("check-" + m + ".txt")).write_bytes(ck.stdout)
    if ck.returncode:
        raise RuntimeError("Kernel replay failed for " + m)
    if ck.stdout.strip():
        raise RuntimeError("Inspect nonempty kernel output for " + m)
    reports[kind + "-kernel.txt"] = (
        "module " + m + "\ncommand leanchecker --fresh " + m +
        "\nLean revision " + VERSIONS[kind] + "\naggregate source SHA-256 (LF) " +
        sha256(s.encode("utf-8")).hexdigest() + "\nexit 0\ncombined output SHA-256 " +
        sha256(ck.stdout).hexdigest() + "\n")
    review_strings(reports, build, args.compare)
    print("Replayed", m, "with imports. Kernel checker exited 0 with no diagnostics.")


if __name__ == "__main__":
    main()
