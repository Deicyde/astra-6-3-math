"""Add checks to disposable drivers after verifying the release manifests."""
from pathlib import Path
import sys


def once(text,old,new):
    assert text.count(old)==1,old
    return text.replace(old,new)


def drivers(out):
    driver=Path("replay.sh").read_text()
    marked=Path("sources/team/H32/mark35run.sh").read_text()
    lean=Path("checklean.sh").read_text()
    run=Path("sources/team/J3/lower/lean/run.sh").read_text()
    hat=Path("sources/team/H32/hat35run.sh").read_text()
    include='g++ -include "$AUDIT/check_worker.hpp" '
    for code,name,count in [(hat,"hat.sh",1),(run,"run.sh",4)]:
        assert code.count("g++ ")==count
        code=code.replace("g++ ",include)
        if name=="run.sh":
            code=once(code,"  python3 -B formula.py",
                      '  python3 -B formula.py\n  python3 -B "$AUDIT/instrument_replay.py" disks')
        (out/name).write_text(code)
    lean=once(lean,"for n in prep base mass virt;",
              'cp "$TMPDIR/run.sh" run.sh\nfor n in prep base mass virt;')
    (out/"lean.sh").write_text(lean)
    driver=once(driver,"bash checklean.sh",'bash "$TMPDIR/lean.sh"')
    driver=once(driver,"bash hat35run.sh",'bash "$TMPDIR/hat.sh"')
    driver=once(driver,"bash mark35run.sh",'bash "$TMPDIR/measured.sh"')
    marked=once(marked,'    g++ "${gccopts[@]}" -fopenmp "$n.cpp"',
                '    '+include+' -I. "${gccopts[@]}" -fopenmp "$TMPDIR/$n.cpp"')
    marked=once(marked,'g++ "${gccopts[@]}" ../H5/exportdual.cpp',
                include+'"${gccopts[@]}" ../H5/exportdual.cpp')
    prod='"$S/mark35prod" 0 192 "$S"'
    pair='"$S/mark35pair" "$S" "$S/dual.bin"'
    marked=once(marked,prod,'''(cd "$S" && sha256sum p{0..295}.{bin,bnd} freq.log >"$TMPDIR/cell.sha256")
'''+prod+'''
cat "$S"/centres-{0..191}.txt >"$TMPDIR/centres.txt"
python3 -B "$AUDIT/check_background.py" hat35freq.dat "$TMPDIR/centres.txt"''')
    marked=once(marked,pair,'''(cd "$S" && sha256sum mn{0..191}.bin dual.bin >"$TMPDIR/pair.sha256")
'''+pair+'''
python3 -B "$AUDIT/check_contractions.py" "$S"
(cd "$S" && sha256sum -c --quiet "$TMPDIR/cell.sha256" && sha256sum -c --quiet "$TMPDIR/pair.sha256")
sha256sum "$TMPDIR/cell.sha256" "$TMPDIR/pair.sha256"
echo "Checked every marked work item: 296 cells and 192 frequency products"''')
    (out/"measured.sh").write_text(marked)
    (out/"replay.sh").write_text(driver)
    for target in ("mark35go","mark35prod","mark35pair","mark35freq"):
        name=target+".cpp"
        s=(Path("sources/team/H32")/name).read_text()
        if target=="mark35go":
            marker="void cell(int n,string path){"
            s=once(s,marker,marker+"\n arithmetic_check::Guard guard;")
        if target=="mark35prod":
            marker="void run(int h,const string&path,const array<Fourier,5>&bg){"
            s=once(s,marker,marker+'''
 arithmetic_check::Guard guard;
 FILE *centres=fopen((path+"/centres-"+to_string(h)+".txt").c_str(),"w");
 assert(centres);''')
            marker="A[s].v[4*i+j]={double(x.x.v*a),double(x.y.v*a)};"
            s=once(s,marker,marker+r'''
    auto converted=A[s].v[4*i+j];
    assert(fprintf(centres,"%d %d %d %d %a %a\n",s,h,i,j,converted.x,converted.y)>0);''')
            s=once(s,'auto left=make_unique<Field>()','assert(!fclose(centres));\n auto left=make_unique<Field>()')
        (out/name).write_text(s)


def disks():
    for src in ("gapgatecert31.cpp","gap-vbase.hpp"):
        path=Path(src)
        s=once(path.read_text(),"return up(sqrtl(x*x+y*y));",
               "R s=x*x+y*y;return arithmetic_check::norm(s,up(sqrtl(s)));")
        path.write_text(s)


if __name__=="__main__":
    assert __debug__
    if sys.argv[1]=="disks":
        disks()
    else:
        drivers(Path(sys.argv[1]))
