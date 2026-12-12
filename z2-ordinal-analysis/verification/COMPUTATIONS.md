# Computational evidence

The mathematical implications in §§1–30 and Appendices A–B are proved on paper. None takes a numerical experiment or an unproved computer search as a premise. The formal assertions in §31 have the more limited meaning set out there and in [C50](CLAIMS.md). The following procedures distinguish a rebuild of proofs, a replay with the same kernel, and an integrity check on archived transcripts. All paths are relative to the directory containing [PROJECT.md](../PROJECT.md).

## E01 · Reproduction environment

* The release runs used Windows x86-64, Python 3.12.14 with the standard library, and Git 2.50.1.windows.1. All Lean invocations used the actual compiler paths. Supply the corresponding absolute paths including `.exe` on Windows. Use an empty work directory outside the release. The two sets of local object files are incompatible.
* The [standalone project](lean/Pivot/README.md) used Lean 4.33.0, `d8b18978322de05a8f3dba51ef03cf5461676c17`. The [ordinal adapters](lean/Ordinal/README.md) and both theorem projects used Lean 4.33.0-rc1, `62eed1db4d67327ec8120be05f1a1b0847d74561`. The target in both cases was `x86_64-w64-windows-gnu`. Each toolchain supplies its own `leanchecker`. No local proof build requires a network connection after dependency preparation.
* The following commands use shell notation. Change the first three values. The Python drivers set the library search paths for the chosen builds. If using Elan, `elan which` with the appropriate toolchain can locate the compiler. Supply the resolved binary, since the replay driver finds the checker in the same directory.

```sh
W=/absolute/path/to/empty-work-directory
LEAN=/absolute/path/to/lean-4.33.0/bin/lean
RC=/absolute/path/to/lean-4.33.0-rc1/bin/lean
B="$PWD/verification/lean"
P="$W/pivot"
U="$W/upstream"
O="$W/ordinal"
ROWS="$W/rows/bms-bounds"
PKG="$ROWS/.lake/packages"
```

The inputs to the runs are the files hashed by [SHA256SUMS](../SHA256SUMS), the indicated toolchains, and the external sources and libraries pinned in E03. Within Lean source and log tables `sha256_lf` denotes SHA-256 on bytes with CRLF converted to LF. The release manifest always uses exact file bytes.

## E02 · Standalone finite reduction

```sh
python -B "$B/Pivot/check.py" --lean "$LEAN" --build "$P"
python -B "$B/replay.py" Pivot --lean "$LEAN" --build "$P" --compare
```

The [build driver](lean/Pivot/check.py) checks the hash of the reference file and compiles all 195 modules in dependency order with only the build directory on `LEAN_PATH` in addition to the toolchain. Each compile runs with `-j1`. It checks the axiom list against each explicit request. The release build completed all 195. The 123 local requests are augmented with `FiniteCopy.Proof.extract_result` and `FiniteCopy.Proof.height_barrier` in the aggregate. See the [files and hashes](lean/evidence/Pivot-modules.tsv), [module output](lean/evidence/Pivot-logs.txt), [125 types and axiom reports](lean/evidence/Pivot-statements.txt) and [replay result](lean/evidence/Pivot-kernel.txt). SHA-256 of the type and axiom transcript is `6ca6d7e21e476cf7a454013a28a12d8a3b7713191ff9593826969f23f2bc2c21`.

Read the types with the arithmetic signature, proof acceptance, variable and width conventions in §31. The accepted-tree descent and the order on moves have explicit hypotheses. The finite proofs establish no assertion that a particular paper proof has been formalized in PRA. [C50](CLAIMS.md) identifies the maps of the paper that these formal results check.

The five executable examples below reproduce during compilation. They check the observed behavior of selected transformations. Universal assertions require the theorem proofs.

| Input and implementation | Output | Interpretation |
| --- | --- | --- |
| [PivotExample](lean/Pivot/PivotExample.lean), `report 17` | `(17, 21, 0, 7, 1, true)` | Wrapped cut rank and seed height, compressed cut rank and seed height, number of instances, acceptance. |
| [PivotCutTests](lean/Pivot/PivotCutTests.lean), `runNormal eq_ok` | `(1, 0, 14, true)` | Input cut count and rank, output length including facts, acceptance of the readback. An atomic cut has rank zero. |
| Same, `binderRun` | `(0, 0, 38, true)` | The same fields for equality transport through a binder. |
| Same, `highRun 17` | `(7, 17, 85, true)` | The same fields for the wrapped search proof. |
| [PivotFragmentTest](lean/Pivot/PivotFragmentTest.lean), `report` | `(46, 1, true, false, true)` | Output length, number of matrices, occurrence of the instance at 37, occurrence of its uninstantiated source, acceptance of the readback. |

## E03 · Rebuild the external inputs to the ordinal comparison

Use the exact [finite-row revision](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/tree/837d7d02f96a1955b1a72ae97658fa267fb45a3b/bms-bounds). Its [Lake manifest](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/837d7d02f96a1955b1a72ae97658fa267fb45a3b/bms-bounds/lake-manifest.json) pins the [full comparison](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) and Mathlib `eba3d887fc52c98627f4b81507c0efc3096e91b9` together with the other dependencies. Use the `lake` for the pinned toolchain. From a fresh directory, the dependency preparation is

```sh
git clone https://github.com/hzyhhzy/proof-theoretic-ordinal-results.git "$W/rows"
git -C "$W/rows" checkout --detach 837d7d02f96a1955b1a72ae97658fa267fb45a3b
(
  set -e
  cd "$ROWS"
  lake exe cache get Mathlib.Computability.RE Mathlib.Computability.Primrec.List \
    Mathlib.Logic.Godel.GodelBetaFunction Mathlib.SetTheory.Ordinal.Family
  python -B Upper/prepare.py "$PKG/z2_eq_bm4"
  python -B Upper/prepare.py "$PKG/z2_eq_bm4" --check
)
```

The release run used a source tree obtained by Git object identity and a separate existing package directory at the manifest revisions. One can therefore set `PKG` to such a directory. The preparation script reads the pinned Git objects and checks the 35 generated modules against the hashes in `Upper/fork-edits.json`. All 35 are in the dependency closure. No external checkout or Mathlib cache is supplied in this release.

```sh
python -B "$B/rebuild_upstream.py" --rows "$ROWS" --packages "$PKG" \
  --lean "$RC" --build "$U" --jobs 2
python -B "$B/collect_upstream.py" --build "$U"
```

The [driver](lean/rebuild_upstream.py) traverses local imports from `Z2BM4.Equality`, `RowLimit` and `Forest`. It compares [the ordered table of inputs](lean/evidence/upstream-sources.tsv) before compilation and checks the package revisions. The table includes five metadata or preparation files. Its SHA-256 is `317c377e8a0b3031b80ebb061a4e0685ad3a5cc893520af1a6787960c654fc22`. The compiler builds into an empty directory. The search path omits all old objects of both theorem projects. It uses installed artifacts of their library dependencies. Jobs have separate module logs. The sequential order of completion of unrelated jobs is immaterial.

The run completed 216 modules of the full comparison and 239 of the finite-row project. The [collector](lean/collect_upstream.py) requires all 455 nonempty objects and reads every log in table order. There were 243 axiom reports from 134 modules. The other logs were empty. The [complete nonempty output](lean/evidence/upstream-logs.txt) has SHA-256 `4eb2253b56d1cffe20adc19fdf9688f2b955ca9dcd24b78215cd591c1267879f`. The two identities actually used in the adapters are queried explicitly in E04.

## E04 · Compare ordinal statements

```sh
python -B "$B/Ordinal/check.py" --rows "$ROWS" --packages "$PKG" \
  --upstream "$U" --lean "$RC" --build "$O"
python -B "$B/replay.py" Ordinal --rows "$ROWS" --packages "$PKG" \
  --upstream "$U" --lean "$RC" --build "$O" --compare
```

The [driver](lean/Ordinal/check.py) built 73 modules into a fresh directory, 68 shared sources from Pivot plus 5 from Ordinal. The local [reference adapter](lean/Ordinal/BM4Reference.lean) imports the upstream BM4 module to keep the type identities the same. There are ten local requests. The replay adds `Z2BM4.z2_eq_bm4` and `BMSBounds.pto_eq_next_row`. See the [files and hashes](lean/evidence/Ordinal-modules.tsv), [module output](lean/evidence/Ordinal-logs.txt), [12 types and axiom reports](lean/evidence/Ordinal-statements.txt) and [replay result](lean/evidence/Ordinal-kernel.txt). SHA-256 of the type and axiom transcript is `6933c14e54adf03b61b9697ff1b19adb081b0e367efec421059e7e1e3245fd7c`.

The fragment equality here has the hypothesis 1 ≤ n. The interval starts at the finite-row ordinal itself and ends just before the next. The adapter's ordinal is the one specified by the external theory project. [S02](SOURCES.md) and [C12, C26, C50](CLAIMS.md) address the comparison with the paper's conventions. In particular the adapter does not certify an individual unguarded well-order proof in a subsystem.

## E05 · What the replay verifies

The [replay program](lean/replay.py) writes a short module into each build directory. It imports each locally compiled module in dependency order. The module runs `#check` and then `#print axioms` on the sorted union of the local requests and the two extra names specified for that build. The program then invokes the corresponding compiler's checker in that directory, with the same library path.

```text
leanchecker --fresh ProofInventoryPivot
leanchecker --fresh ProofInventoryOrdinal
```

The mode was checked in `replayFromFresh` of `LeanChecker.lean` in both installed toolchains. It replays the constants including imports into a fresh environment using Lean's own kernel. Both invocations exited with code 0 and empty output. The two kernel records include the SHA-256 of the generated source and of the combined diagnostic stream. The aggregate reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`. These are dependency reports for the named declarations. They do not assert an absence of other declarations in the installed libraries.

The first production of transcripts omitted `--compare`. With that flag, each newly generated set of four reports is also compared against this release. No `--inspect` shortcut substitutes for compilation or replay. The generators operate on the specified sources with their actual import and directive syntax. They are not general parsers for Lean. Trust in the formal checks includes the toolchains, kernel, runtime, supplied libraries, build environment and correspondence of the formal statements with the intended assertions. There is no separate proof checker or formal metaproof about the compiler. No numerical tolerance or probabilistic acceptance criterion enters the checks.

## E06 · File integrity, invalid inputs and the manuscript

```sh
python -B verification/check.py
python -B verification/check.py --negative --rebuild
```

The [inventory check](check.py) requires all released files in the manifest other than the manifest itself. It excludes Git metadata and Python bytecode cache directories. It checks the article's literal label and citation syntax, the local modules, the logs, the aggregate statement inventories, the generated source digests, the kernel records and the external pin table. This compares archived data. E02–E05 are needed to rerun the proofs.

The negative tests use temporary files or in-memory copies. The script rejects each of the following and checks the corresponding positive controls where applicable.

1. A byte change under an unchanged checksum.
2. A repeated manifest path.
3. A different BM4 reference.
4. An unapproved axiom at the module check.
5. An omitted report for a requested name.
6. The placeholder axiom `sorryAx`.
7. An unapproved axiom at the aggregate check.
8. A duplicate aggregate record.
9. A missing label that the manuscript references.

The rebuild uses MiKTeX-pdfTeX 4.21 (MiKTeX 25.3), the installed AMS article class, fonts and packages, and Poppler `pdftoppm` 26.11.0. No supplemental bibliography or figure files are needed. The driver runs three passes of `pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Z2.tex` on the exact source in an empty temporary directory. It examines the final log, allowing the MiKTeX message that shell escape is disabled. It renders the archived and rebuilt PDF with `pdftoppm -scale-to 1200` and compares the SHA-256 of every PPM file in numerical order.

The last source has 209 distinct labels and 16 bibliography entries. All nine rejection tests passed. All 100 page images agreed. The SHA-256 of the ordered list of lowercase page hashes, each terminated by LF, is `ecb355312459fcb6e208d69ca9b02756001a52cf92a60747bf0174a2208f48a9`. Document dates can alter PDF bytes. Different fonts or renderers can change page images. Inspect differences before attributing them to the mathematics.
