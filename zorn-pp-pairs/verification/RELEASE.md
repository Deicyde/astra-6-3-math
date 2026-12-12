# Release 1.0.0 · 12 December 2026

**Protocol_A tracked author verification** · [Framework edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md) · [Annotated tag](https://github.com/elliotglazer/astra-6-3-math/tree/zorn-pp-pairs-v1.0.0/zorn-pp-pairs)

The release boundary is `zorn-pp-pairs/`. The annotated tag identifies the commit containing the [TeX](../manuscript/zorn-pp-pairs.tex), [PDF](../manuscript/zorn-pp-pairs.pdf), supporting records, scripts and [SHA256SUMS](../SHA256SUMS). The manifest hashes the other 13 files. The commit and tag bind the manifest.

## V01 · Mathematical scope

The [brief](../PROJECT.md) specifies ZF⁻ with full Separation and Collection. The manuscript proves a countable transitive set model in ZFC, with nonderivability conditional on consistency of ZFC. No independent peer review or formal verification is claimed.

The author checked the assembled argument against the [inventory](CLAIMS.md) after the [recorded changes](FINDINGS.md). This covered the two finite-stage constructions and the nondegenerate pairing, projections, lifting and conjugacy, both interpretations of names, Collection, the chain and swap arguments, intersection and simultaneous realization for quotients, and extraction in the ground. The check of the title, abstract and Theorem 1.1 is M02. The [background record](SOURCES.md) gives the source boundary. There is no known unresolved required mathematical premise, essential computation or external source check. Author review is fallible.

## V02 · Reproduction

Run the commands below in `zorn-pp-pairs/` at the tag. Use Python 3.9 or later and pdfLaTeX, substituting `python3` if necessary. The Python scripts use only the standard library.

```sh
git rev-parse 'zorn-pp-pairs-v1.0.0^{commit}'
python scripts/verify.py
python scripts/negative_test.py
python scripts/build.py
```

The check of the tracked inventory is active in a checkout of the containing Git repository. To repeat the PDF byte comparison in the recorded environment use

```sh
python scripts/build.py --check-bytes
```

The build copies the single TeX file to a fresh directory under `build/` and makes three passes with shell escape disabled. On MiKTeX it disables the package installer. There are no external illustrations or generated mathematical inputs. The build fixes `SOURCE_DATE_EPOCH=1797033600`, `FORCE_SOURCE_DATE=1` and `TZ=UTC`. The default and byte-check modes leave the release PDF untouched. Differences in TeX distributions, fonts or package versions can change PDF bytes.

## V03 · Recorded checks

| ID | Input and procedure | Result and boundary |
| --- | --- | --- |
| V03a | `verify.py` and the release files | All 13 manifest entries matched. The 14-file project inventory agreed with Git. Local Markdown links, PDF envelope, reviewed manuscript hashes, 41 TeX labels and 65 reference occurrences passed. Each label occurs in the inventory. |
| V03b | `negative_test.py` on isolated copies | The unmodified copy was accepted. Appending a TeX comment was rejected for a manifest mismatch. A missing local link was rejected even after the test recomputed the altered payload's digests. |
| V03c | `build.py --check-bytes` from the listed TeX | The fresh PDF matched the distributed copy byte for byte. The log had no unresolved references, missing glyphs or overfull boxes. The expected epstopdf warning concerns disabled shell escape. There are no EPS inputs. |
| V03d | Poppler rendering of all pages and visual inspection, with pypdf text extraction | 16 letter-size pages, 370194 bytes. Checked the statements, displayed formulas, section and page breaks, margins and opening and closing material. No material clipping or collision was observed. |

The two negative cases check the integrity tool only. Neither a successful build nor the inventory check establishes mathematical correctness. No software result is used as a premise in the proof.

## V04 · Files and environment

```text
ca55eaff13dc62eee1fa2f8ffec38167a2683339e0aef43bd8cc1a06a6542310  manuscript/zorn-pp-pairs.tex
a818e322d8573e6ea579ff2d587d0b7d2bfe48edf4f082114a12c6e3e4976d89  manuscript/zorn-pp-pairs.pdf
```

Recorded on Windows with Python 3.12.14, Git 2.50.1.windows.1, MiKTeX 25.3 (pdfTeX 1.40.27), LaTeX2e 2024-11-01 patch level 2, amsart 2.20.6, geometry 5.9, amsmath 2.17t, amssymb 3.01, mathtools 1.31 and hyperref 7.01l. The optional visual inspection used Poppler 26.11.0 and pypdf 6.21.4. To render after building, run the following command from the project directory.

```sh
pdftoppm -png -r 99 manuscript/zorn-pp-pairs.pdf build/page
```
