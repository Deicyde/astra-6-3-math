#!/usr/bin/env python3
"""SV proof input V. Run only after inspecting the locked sources and tools.

The project directory is read-only throughout. The checkout and its build cache
are external. A fresh temporary directory holds the two project elaborations,
the exported theorem and a small deliberately invalid proof.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import tempfile

FORMAL = Path(__file__).resolve().parents[1] / "formal"
LOCK = json.loads((FORMAL / "proof-lock.json").read_text(encoding="utf-8"))
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ROOT = "Smoothings.inputs"


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for buf in iter(lambda: f.read(1024*1024), b""):
            h.update(buf)
    return h.hexdigest()


def run(d, *args, env=None):
    sp.run(args, cwd=d, check=True, env=env)


def read(d, *args):
    return sp.check_output(args, cwd=d, encoding="utf-8", errors="strict").strip()


def git(d, *args):
    return read(d, "git", *args)


def pin(d, revision, tree):
    check(git(d, "rev-parse", "HEAD") == revision, f"wrong commit in {d}")
    check(git(d, "rev-parse", "HEAD^{tree}") == tree, f"wrong tree in {d}")
    check(not git(d, "status", "--porcelain", "--untracked-files=normal"),
          f"modified checkout {d}")


def audit(d, dependencies=True):
    pin(d, LOCK["revision"], LOCK["tree"])
    for name, digest in LOCK["sha256"].items():
        check(sha(d / name) == digest, f"wrong bytes for {name} (use LF)")
    names = sorted(git(d, "ls-files", "*.lean").splitlines())
    check(len(names) == LOCK["lean_file_count"], "source count")
    data = "".join(sha(d / name) + "  " + name + "\n" for name in names)
    check(hashlib.sha256(data.encode()).hexdigest() == LOCK["lean_files_digest"],
          "tracked Lean source hash mismatch")
    manifest = json.loads((d / "lake-manifest.json").read_text(encoding="utf-8"))
    pkgs = {p["name"]: (p["rev"], p["url"]) for p in manifest["packages"]}
    check(pkgs == {name: (p["commit"], p["url"])
                   for name, p in LOCK["packages"].items()}, "package lock mismatch")
    if dependencies:
        for name, p in LOCK["packages"].items():
            pin(d / ".lake" / "packages" / name, p["commit"], p["tree"])
    print(f"source lock OK, {len(names)} tracked Lean files", flush=True)


def fetch(d, url, revision):
    # The destination must not exist. Never reset a user's checkout.
    d.mkdir(parents=True, exist_ok=False)
    run(d, "git", "init", "-q")
    run(d, "git", "config", "--local", "core.autocrlf", "false")
    run(d, "git", "config", "--local", "core.longpaths", "true")
    run(d, "git", "remote", "add", "origin", url)
    run(d, "git", "fetch", "--depth=1", "--no-tags", "origin", revision)
    run(d, "git", "checkout", "--quiet", "--detach", revision)


def export(d, module, decl, tmp, target):
    # The caller provides a clean Lake environment for the pinned project.
    env = os.environ.copy()
    env["LEAN_PATH"] = str(tmp) + (os.pathsep + env["LEAN_PATH"]
                                  if env.get("LEAN_PATH") else "")
    with target.open("wb") as f:
        sp.run(["lake", "env", "leanexport", module, "--", decl],
               cwd=d, env=env, stdout=f, check=True)


def inspect_export(path, root, allowed):
    """Inspect declarations in a Lean 3.1 format NDJSON export, not proof terms.

    The kernel replays below check the terms. This name check requires a theorem
    with the expected name and the declared axiom list. It is additional to the
    source-level type check, not a substitute for comparing statements.
    """
    names = {0: ""}
    ax = []
    found = 0
    counts = Counter()
    with path.open("rb") as f:
        for line in f:
            if b'"ie":' in line or b'"il":' in line:
                continue  # expression and universe records from our exporter
            rec = json.loads(line)
            if "meta" in rec:
                check(rec["meta"]["lean"]["githash"] == LOCK["lean"], "exporter")
            elif "in" in rec:
                segment = rec.get("str", rec.get("num"))
                base = names[segment["pre"]]
                piece = segment.get("str", segment.get("i"))
                names[rec["in"]] = (base + "." if base else "") + str(piece)
            elif "axiom" in rec:
                check(not rec["axiom"]["isUnsafe"], "unsafe axiom")
                ax.append(names[rec["axiom"]["name"]])
            elif "thm" in rec:
                found += (names[rec["thm"]["name"]] == root)
                counts["theorems"] += 1
    check(found == 1, "missing or repeated exported theorem")
    check(sorted(ax) == sorted(allowed), f"wrong axioms {ax}")
    print("export", root, counts["theorems"], "theorems, axioms", sorted(ax),
          "sha256", sha(path), flush=True)


def replay(d, path, ok):
    cfg = path.with_suffix(".json")
    cfg.write_text(json.dumps({
        "use_stdin": False, "export_file_path": str(path),
        "permitted_axioms": sorted(AXIOMS), "unpermitted_axiom_hard_error": True,
        "num_threads": 4, "nat_extension": True, "string_extension": True,
    }), encoding="utf-8")
    for name, args in [("leanchecker", ["--from-export", path]),
                       ("nanoda_bin", [cfg])]:
        r = sp.run(["lake", "env", name, *args], cwd=d,
                   stdout=sp.PIPE, stderr=sp.STDOUT)
        log = r.stdout.decode("utf-8", "replace")
        if ok:
            check(r.returncode == 0, f"{name} rejected the export\n{log[-1400:]}")
            if name == "leanchecker":
                check("accepts the solution" in log, "missing acceptance")
            print(name, "accepted", path.name, flush=True)
        else:
            check(r.returncode != 0 and re.search(
                  r"(?i)reject|mismatch|type check|assertion.*failed|defeq|not def|not equal", log),
                  f"{name} did not reject altered proof as expected\n{log[-1200:]}")
            print(name, "rejected altered proof", flush=True)


def control(d, tmp):
    # Substituting a theorem's type for its proof keeps the data format valid.
    good = tmp / "add.ndjson"
    export(d, "Init", "Nat.add_comm", tmp, good)
    inspect_export(good, "Nat.add_comm", set())
    replay(d, good, True)
    lines = good.read_bytes().splitlines()
    last = json.loads(lines[-1])
    thm = last["thm"]
    check(thm["value"] != thm["type"], "control was already damaged")
    thm["value"] = thm["type"]
    lines[-1] = json.dumps(last, separators=(",", ":")).encode()
    bad = tmp / "bad.ndjson"
    bad.write_bytes(b"\n".join(lines) + b"\n")
    replay(d, bad, False)


def prove(d, tmp):
    text = (FORMAL / "Spectrum.lean").read_text(encoding="utf-8")
    old = "Cardinal.aleph 1"
    check(text.count(old) == 1, "cardinality location changed")
    src = tmp / "Spectrum.lean"
    src.write_bytes(text.replace(old, "Cardinal.aleph 0").encode())
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "-R", str(tmp)]
    r = sp.run([*cmd, str(src)], cwd=d, stdout=sp.PIPE, stderr=sp.STDOUT)
    log = r.stdout.decode("utf-8", "replace")
    check(r.returncode != 0 and "type mismatch" in log.lower() and
          "independent_challenge" in log, "wrong target was not rejected by type\n" + log[-1200:])
    print("altered count rejected by type", flush=True)
    src.write_bytes(text.encode())
    r = sp.run([*cmd, "-o", str(tmp / "Spectrum.olean"), str(src)],
               cwd=d, stdout=sp.PIPE, stderr=sp.STDOUT)
    log = r.stdout.decode("utf-8", "replace")
    print(log, flush=True)
    check(r.returncode == 0 and "SV: both axiom closures checked." in log,
          "statement or axiom check failed")
    proof = tmp / "spectrum.ndjson"
    export(d, "Spectrum", ROOT, tmp, proof)
    inspect_export(proof, ROOT, AXIOMS)
    replay(d, proof, True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="external directory for the AFK proof")
    parser.add_argument("--fetch", action="store_true", help="create a new checkout")
    parser.add_argument("--cache", action="store_true", help="fetch official Mathlib cache")
    parser.add_argument("--controls-only", action="store_true", help="lock and small controls only")
    args = parser.parse_args()
    d = args.checkout.resolve()
    if args.fetch:
        fetch(d, LOCK["upstream"], LOCK["revision"])
        audit(d, False)
        for name, p in LOCK["packages"].items():
            fetch(d / ".lake" / "packages" / name, p["url"], p["commit"])
    audit(d)
    version = read(d, "lake", "env", "lean", "--version")
    check(LOCK["lean"] in version, f"unexpected compiler {version}")
    print(version, flush=True)
    if args.cache:
        roots = (FORMAL / "cache-roots.txt").read_text(encoding="utf-8").split()
        run(d, "lake", "exe", "cache", "get", *roots)
    with tempfile.TemporaryDirectory(prefix="sv-") as scratch:
        tmp = Path(scratch).resolve()
        control(d, tmp)
        if not args.controls_only:
            run(d, "lake", "build", "Palomar.Solution", "Cli")
            for src in ["Palomar/Solution.lean", "Tests/SolutionAxioms.lean"]:
                run(d, "lake", "env", "lean", "-DwarningAsError=true", src)
            prove(d, tmp)
    audit(d)
    print("SV controls passed" if args.controls_only else "SV input V and named instance passed", flush=True)


if __name__ == "__main__":
    main()
