# Release 1.0.1 · 12 December 2026

**Protocol_A tracked author verification** · [Edition 2, November 13, 2026](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md) · [Annotated tag](https://github.com/elliotglazer/astra-6-3-math/tree/kp-power-set-v1.0.1)

This release contains the complete TeX manuscript, PDF and supporting evidence. The annotated tag identifies the commit containing this record and [SHA256SUMS](../SHA256SUMS). The manifest covers the 13 other files in this project. The tag binds the manifest.

**Documentation correction.** [Version 1.0.0](https://github.com/elliotglazer/astra-6-3-math/tree/kp-power-set-v1.0.0/kp-power-set) incorrectly described EPS inputs in V03. The build copies one TeX source into an empty directory and requires no illustrations. Version 1.0.1 corrects the description and updates release pointers and the manifest. The TeX, PDF, proof checks, scripts and review scope are unchanged.

## V01 · Author review

The [project brief](../PROJECT.md) fixes the targets. The author checked the assembled arguments after the substantive changes recorded in [R01–R08](FINDINGS.md).

* [KP](CLAIMS.md) covers the enumeration, the constructible cut and the new Appendix A, the sign diagonal, the oracle replay, the two extension theorems and the sample consistency argument. The finite bound is proved in the paper. K01–K15 account for the title, abstract, Theorems 1.1 and 7.1 and Corollaries 1.2 and 8.1.
* [F01–F03](FOUNDATIONS.md) give the background arguments. [S01–S04](SOURCES.md) distinguish literature comparisons from proof dependencies. There is no known outstanding required premise, source qualification or computation. The consistency and model hypotheses are retained exactly as in the project brief.

Earlier same-family model reviews covered prior drafts at the scopes in the findings ledger. The assembled release has author verification only. There is no outside review, independent certification or proof-assistant verification. The mathematical argument and inventory are fallible.

## V02 · Reproduce from the tag

Run these commands from inside `kp-power-set/` in a clean checkout. Python uses only its standard library. In a shell where Python is named `python3`, substitute that executable.

```sh
git rev-parse 'kp-power-set-v1.0.1^{commit}'
python scripts/verify.py
python scripts/build.py
```

Verification checks the payload digests, the project's tracked-file inventory when a Git checkout is present, local Markdown file links, TeX labels and citations, and PDF header and end markers. It does not check the mathematical inferences. The build uses three pdfLaTeX passes on this manuscript, copying only the single source into a fresh directory under `build/`. No bibliography generator, external figures, shell escape or online computation is needed. The default leaves the distributed PDF untouched.

For byte comparison in the recorded environment use the following command instead of the ordinary build.

```sh
python scripts/build.py --check-bytes
```

The opt-in `--install` writes the regenerated PDF into `manuscript/`. Maintainers can regenerate the manifest with `python scripts/verify.py --write-manifest` after staging the complete file list. Refreshing a manifest is a release action and is unnecessary for verification.

## C01 · Computation boundary

No numerical computation, enumeration by software, generated data set or external checker is a premise. The finite syntax transformations, diagonal templates, game trees and arithmetic indices are specified in §§2–7 and Appendix A. Their correctness is mathematical, including the nonstandard inputs. The scripts check reproducibility and document integrity.

## V03 · Builds and file checks

Python 3.12.14, Git 2.50.1.windows.1, MiKTeX 25.3, MiKTeX-pdfTeX 4.21 (pdfTeX 1.40.27), LaTeX2e 2024-11-01 patch level 2. The build used amsart 2.20.6, amsmath 2.17t, geometry 5.9, mathtools 1.31, microtype 3.2a, hyperref 7.01l and Latin Modern. The [build script](../scripts/build.py) sets `SOURCE_DATE_EPOCH=1797033600`, `FORCE_SOURCE_DATE=1` and `TZ=UTC` and uses `-no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error`. The expected epstopdf shell-escape notice is allowed explicitly. The manuscript has no EPS inputs.

| Paper | Pages | PDF bytes | TeX labels | Distinct labels used in references | Cited works |
| --- | ---: | ---: | ---: | ---: | ---: |
| [KP](../manuscript/kp-power-set.pdf) | 12 | 434275 | 19 | 14 | 4 |

The final PDF reproduced byte for byte in separate fresh directories. Other TeX distributions, package versions or fonts may change pagination or metadata. Final logs had no unresolved cross-references or overfull boxes. All 12 pages were rendered with Poppler 26.11.0 and inspected in page groups. Text extraction and link inspection used pypdf 6.21.4. These are editorial checks. No rendering tool supplies a mathematical conclusion.

## V04 · Labor record

This shared measurement covers both non-tightness projects together and should be counted once. Through the first assembly checkpoint at 10:37:00 UTC, one author agent worked from 10:04:44 UTC. The elapsed intervals below are grouped by primary activity. The agent-hours column is elapsed time for that single agent, including its tool calls, rounded to three decimals.

| Activity | UTC intervals on 12 December | Elapsed | Agent-hours |
| --- | --- | ---: | ---: |
| Mathematical additions and manuscript repairs | 10:12:53–10:16:35 | 3m 42s | 0.062 |
| Source, proof and findings review | 10:04:44–10:12:53, 10:19:12–10:29:44, 10:31:27–10:34:53 | 22m 07s | 0.369 |
| Build, layout, reproduction and packaging | 10:16:35–10:19:12, 10:29:44–10:31:27, 10:34:53–10:37:00 | 6m 27s | 0.108 |

The measurement excludes the earlier research and draft reviews, subsequent separation into per-paper release directories, Git transport and post-upload verification. Per-phase token telemetry was unavailable. No token counts have been inferred from file sizes.
