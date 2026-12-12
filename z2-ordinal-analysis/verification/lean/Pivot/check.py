"""Check finite copying with the Lean core library. With no modules, build all."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

REFERENCE = "93d9fd57b016143328a80c178ccae51ba3b61d9430a4e189a3bd0472486f8f57"
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def ordering(source):
    files = {p.stem: p for p in source.glob("*.lean")}
    if sha256(files["BM4Reference"].read_bytes()).hexdigest() != REFERENCE:
        raise ValueError("BM4Reference.lean differs from the pinned reference.")
    texts = {k: p.read_text(encoding="utf-8") for k, p in files.items()}
    dependencies = {k: [x for x in re.findall(r"^import (\w+)$", t, re.M) if x != "Init"]
                    for k, t in texts.items()}
    result = []
    while len(result) < len(files):
        batch = sorted(k for k in files if k not in result and
                       all(x in result for x in dependencies[k]))
        if not batch:
            raise ValueError("Unresolved dependency: " + str(sorted(set(files)-set(result))))
        result.extend(batch)
    return result, dependencies


def audit(source, module, data):
    if re.search(rb"(?i)sorryAx|error:|declaration uses .sorry.", data):
        raise ValueError(f"Lean diagnostics in {module}")
    s = (source / (module + ".lean")).read_text(encoding="utf-8")
    transcript = " ".join(data.decode("utf-8", errors="replace").split())
    for name in re.findall(r"^#print axioms (\S+)", s, re.M):
        m = re.search("'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", transcript)
        if m:
            unknown = set(m[1].split(", ")) - AXIOMS
            if unknown:
                raise ValueError(f"Unexpected axioms {unknown} in {name}")
        elif f"'{name}' does not depend on any axioms" not in transcript:
            raise ValueError(f"No axiom record for {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, default=shutil.which("lean"))
    parser.add_argument("--build", type=Path)
    parser.add_argument("--inspect", action="store_true",
                        help="Only check existing log and object timestamps, without starting Lean")
    parser.add_argument("modules", nargs="*")
    args = parser.parse_args()
    source = Path(__file__).resolve().parent
    if not args.inspect and not args.lean:
        parser.error("Supply --lean with the path to the Lean 4.33.0 executable")
    if args.inspect and not args.build:
        parser.error("--inspect requires --build")
    order, deps = ordering(source)
    build = (args.build or Path(tempfile.mkdtemp(prefix="pivot-proof-"))).resolve()
    build.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(build))
    selected = args.modules or order
    for module in selected:
        if module not in order:
            raise ValueError("Choose a module present in this project.")
        out = build / (module + ".olean")
        log = build / (module + ".log")
        if args.inspect:
            stamp = out.stat().st_mtime_ns
            if not out.stat().st_size:
                raise ValueError(f"Empty object: {out}")
            for p in [source/(module+".lean")] + [build/(x+".olean") for x in deps[module]]:
                if stamp < p.stat().st_mtime_ns:
                    raise ValueError(f"Stale {out.name} relative to {p.name}")
            audit(source, module, log.read_bytes())
            continue
        cmd = [str(args.lean.resolve()), "-j1", "--root=" + str(source), "-o", str(out),
               str(source / (module + ".lean"))]
        proc = subprocess.run(cmd, cwd=source, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, env=env)
        log.write_bytes(proc.stdout)
        if proc.stdout:
            sys.stdout.buffer.write(proc.stdout)
            sys.stdout.buffer.flush()
        if proc.returncode:
            raise SystemExit(f"{module} failed. See {log}")
        audit(source, module, proc.stdout)
        print(f"{module} checked", flush=True)
    print(len(selected), "modules", "inspected" if args.inspect else "checked", "in", build)


if __name__ == "__main__":
    main()
