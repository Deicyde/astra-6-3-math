"""Verify the ordinal adapters against the compiled finite-row project and its dependencies."""
import argparse
from pathlib import Path
import os
import re
import runpy
import subprocess
import sys
import tempfile


def dependencies(source, pivot, goals):
    check=runpy.run_path(str(pivot/"check.py"))
    order, deps=check["ordering"](pivot)
    files={m:pivot/(m+".lean") for m in order}
    roots={p.stem:p for p in source.glob("*.lean")}
    files.update(roots)
    for m,p in roots.items():
        deps[m]=[s for s in re.findall(r"^import ([.A-Za-z0-9_]+)\s*$",p.read_text(encoding="utf-8"),re.M)
                 if s in files]
    result = []
    visiting = set()
    def visit(m):
        if m in result: return
        if m in visiting: raise ValueError("Cyclic import: "+m)
        visiting.add(m)
        for d in deps[m]: visit(d)
        result.append(m)
    for goal in goals or sorted(roots):
        if goal not in files: raise ValueError("Unknown module: "+goal)
        visit(goal)
    return result,deps,files,check


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows",required=True,type=Path,help="Built bms-bounds project")
    parser.add_argument("--lean",required=True,type=Path,help="Lean 4.33.0-rc1")
    parser.add_argument("--build",type=Path)
    parser.add_argument("--pivot",type=Path)
    parser.add_argument("--packages",type=Path,help="Third-party dependencies in a Lake packages directory")
    parser.add_argument("--upstream",type=Path,help="Use the complete output of rebuild_upstream.py")
    parser.add_argument("--inspect",action="store_true")
    parser.add_argument("modules",nargs="*")
    args=parser.parse_args()
    source=Path(__file__).resolve().parent
    pivot=(args.pivot or source.parent/"Pivot").resolve()
    out=(args.build or Path(tempfile.mkdtemp(prefix="triangle-ordinal-"))).resolve()
    out.mkdir(exist_ok=True,parents=True)
    lake=args.rows.resolve()/".lake"
    packages=(args.packages or lake/"packages").resolve()
    upstream=(args.upstream or lake/"build/lib/lean").resolve()
    paths=[out,upstream]
    for lib in sorted(packages.glob("*/.lake/build/lib/lean")):
        if args.upstream and lib.relative_to(packages).parts[0]=="z2_eq_bm4":
            continue
        paths.append(lib)
    if not (paths[1]/"RowLimit.olean").exists():
        raise FileNotFoundError("First build RowLimit in bms-bounds.")
    env=dict(os.environ,LEAN_NUM_THREADS="1",LEAN_PATH=os.pathsep.join(map(str,paths)))
    order,deps,files,check=dependencies(source,pivot,args.modules)
    built=0
    for m in order:
        path=files[m]
        obj=out/(m+".olean")
        log=out/(m+".log")
        inputs=[path]+[out/(x+".olean") for x in deps[m]]
        if not obj.is_file() or not log.is_file() or obj.stat().st_size==0 or any(
               p.stat().st_mtime_ns>obj.stat().st_mtime_ns for p in inputs):
            if args.inspect: raise ValueError("Missing or stale object: "+m)
            cmd=[str(args.lean.resolve()),"-j1","--root="+str(path.parent),"-o",str(obj),str(path)]
            r=subprocess.run(cmd,cwd=source,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            log.write_bytes(r.stdout)
            if r.stdout:
                sys.stdout.buffer.write(r.stdout)
                sys.stdout.buffer.flush()
            if r.returncode: raise SystemExit("Failed "+m+". See "+str(log))
            built+=1
            print(m,"checked",flush=True)
        check["audit"](path.parent,m,log.read_bytes())
    print(len(order),"modules verified,",built,"new builds in",out)


if __name__ == "__main__":
    main()
