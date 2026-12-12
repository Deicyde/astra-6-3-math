"""Collect and compare the diagnostics from a clean upstream build."""
from __future__ import annotations

import argparse
import csv
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
EXPECTED = HERE / "evidence" / "upstream-logs.txt"
UP = runpy.run_path(str(HERE / "rebuild_upstream.py"))


def collect(build):
    with UP["PIN"].open(encoding="utf-8", newline="") as stream:
        names = [r["module"] for r in csv.DictReader(stream, delimiter="\t") if r["module"] != "-"]
    if len(names) != 455 or len(set(names)) != 455:
        raise ValueError("Unexpected pin table")
    blocks = []
    for name in names:
        obj = build / (name.replace(".", "/") + ".olean")
        if not obj.stat().st_size:
            raise ValueError("Empty object for " + name)
        data = (build / (name + ".log")).read_bytes()
        UP["audit_module"](data, name)
        s = data.decode("utf-8").replace("\r\n", "\n")
        if not s:
            continue
        for line in s.splitlines():
            if not re.fullmatch(r"'[\w.']+' (?:depends on axioms: \[[^\]]+\]|does not depend on any axioms)", line):
                raise ValueError("Inspect unexpected output from " + name)
        blocks.append("[" + name + "]\n" + s)
    return "".join(blocks)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--build", type=Path, required=True)
    args = ap.parse_args()
    s = collect(args.build)
    if s != EXPECTED.read_text(encoding="utf-8"):
        raise ValueError("Diagnostics differ from release")
    print("All 455 objects present. Upstream reports agree.")


if __name__ == "__main__":
    main()
