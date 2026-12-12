# Release 1.0.1 · 12 December 2026

**Protocol_A tracked author verification** · [Edition 2, November 13, 2026](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md) · [Annotated tag](https://github.com/elliotglazer/astra-6-3-math/tree/zermelo-ranks-v1.0.1)

This release contains the complete TeX manuscript, PDF and supporting evidence. The annotated tag identifies the commit containing this record and [SHA256SUMS](../SHA256SUMS). The manifest covers the 14 other files in this project. The tag binds the manifest.

**Documentation correction.** [Version 1.0.0](https://github.com/elliotglazer/astra-6-3-math/tree/zermelo-ranks-v1.0.0/zermelo-ranks) incorrectly described EPS inputs in V03. The build copies one TeX source into an empty directory and requires no illustrations. Version 1.0.1 corrects the description and updates release pointers and the manifest. The TeX, PDF, proof checks, scripts and review scope are unchanged.

## V01 · Author review

The [project brief](../PROJECT.md) fixes the targets. The author checked the assembled arguments after the substantive changes recorded in [R09–R21](FINDINGS.md).

* [ZR](CLAIMS.md) covers all twenty sections, with a separate recheck of the simultaneous marker hypothesis, surjection witnesses, two-copy scope, interpretation codes, limit stages and comparison exponents. Z01–Z31 account for the title, abstract, Theorems A–D, Theorem 14.1 and Corollary 14.2.
* [F01–F06](FOUNDATIONS.md) give the background arguments. [S05–S10](SOURCES.md) distinguish literature comparisons from proof dependencies. There is no known outstanding required premise, source qualification or computation. All cardinal and height conventions are as in the project brief.

Earlier same-family model reviews covered prior drafts at the scopes in the findings ledger. The assembled release has author verification only. There is no outside review, independent certification or proof-assistant verification. The mathematical argument and inventory are fallible.

## V02 · Reproduce from the tag

Run these commands from inside `zermelo-ranks/` in a clean checkout. Python uses only its standard library. In a shell where Python is named `python3`, substitute that executable.

```sh
git rev-parse 'zermelo-ranks-v1.0.1^{commit}'
python scripts/verify.py
python scripts/build.py
```

Verification checks the payload digests, the project's tracked-file inventory when a Git checkout is present, local Markdown file links, TeX labels and citations, PDF header and end markers, and C01–C02 below. It does not check the mathematical inferences. The build uses three pdfLaTeX passes on this manuscript, copying only the single source into a fresh directory under `build/`. No bibliography generator, external figures, shell escape or online computation is needed. The default leaves the distributed PDF untouched.

For byte comparison in the recorded environment use the following command instead of the ordinary build.

```sh
python scripts/build.py --check-bytes
```

The opt-in `--install` writes the regenerated PDF into `manuscript/`. Maintainers can regenerate the manifest with `python scripts/verify.py --write-manifest` after staging the complete file list. Refreshing a manifest is a release action and is unnecessary for verification.

## C01 · Binary identities

[Program](../scripts/check-labels.js) · ZR §§5, 8 and 10 · Z07, Z12, Z14

There are no external data files or random seeds. The program enumerates all binary tuples by low-to-high bits of consecutive integers. Addition in $\mathbf F_2$ is XOR and multiplication is ordinary multiplication on bits. Here $t=\theta$, $a,d$ are source bits, $e,k$ their shifts, $u$ the top shift at side zero. The second action has shifts $f,h$ and top constant $v$.

* Six bits check the common mask (5.9), the top offset (5.5) and the sum (5.4). In (5.5) the mixed term comes from $(d+k)(a+e)+da$.
* Nine bits check composition. The second shift is evaluated on the first image. This matters even in characteristic two.
* Four bits check the fixed-pair test in Proposition 8.5 and the two transfer identities (10.1) and (10.2). The roles of the two entry bits are specified next to each comparison in the source.

The check is exhaustive for those finite polynomials and truth tables only. The proof uses their algebraic derivations in the paper. No theorem depends on the program, a numerical approximation or a software axiom.

```sh
node scripts/check-labels.js
```

The observed output matched the expected result and the process returned zero.

```text
Passed: 64 local, 512 composition, 16 swap and transfer assignments.
```

## C02 · Negative control

```sh
node scripts/check-labels.js --negative-control
```

This intentionally deletes the $ke$ term of (5.5). The first counterexample has $d=a=0$ and $e=k=1$, so the correct offset is one and the mutated offset is zero. The standalone command must exit unsuccessfully. The harness requires both failure and the particular diagnostic, so an unavailable runtime or syntax error cannot count as rejection. The observed diagnostic was

```text
Error: top (5.5) failed at {"t":0,"a":0,"d":0,"e":1,"k":1,"u":0}
```

## V03 · Builds and file checks

Python 3.12.14, Node.js 24.24.0, Git 2.50.1.windows.1, MiKTeX 25.3, MiKTeX-pdfTeX 4.21 (pdfTeX 1.40.27), LaTeX2e 2024-11-01 patch level 2. The build used amsart 2.20.6, amsmath 2.17t, geometry 5.9, mathtools 1.31, microtype 3.2a, hyperref 7.01l and Latin Modern. The [build script](../scripts/build.py) sets `SOURCE_DATE_EPOCH=1797033600`, `FORCE_SOURCE_DATE=1` and `TZ=UTC` and uses `-no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error`. The expected epstopdf shell-escape notice is allowed explicitly. The manuscript has no EPS inputs.

| Paper | Pages | PDF bytes | TeX labels | Distinct labels used in references | Cited works |
| --- | ---: | ---: | ---: | ---: | ---: |
| [ZR](../manuscript/zermelo-ranks.pdf) | 54 | 745929 | 96 | 92 | 6 |

The final PDF reproduced byte for byte in separate fresh directories. Other TeX distributions, package versions or fonts may change pagination or metadata. Final logs had no unresolved cross-references or overfull boxes. All 54 pages were rendered with Poppler 26.11.0 and inspected in page groups. Text extraction and link inspection used pypdf 6.21.4. These are editorial checks. No rendering tool supplies a mathematical conclusion.

## V04 · Labor record

This shared measurement covers both non-tightness projects together and should be counted once. Through the first assembly checkpoint at 10:37:00 UTC, one author agent worked from 10:04:44 UTC. The elapsed intervals below are grouped by primary activity. The agent-hours column is elapsed time for that single agent, including its tool calls, rounded to three decimals.

| Activity | UTC intervals on 12 December | Elapsed | Agent-hours |
| --- | --- | ---: | ---: |
| Mathematical additions and manuscript repairs | 10:12:53–10:16:35 | 3m 42s | 0.062 |
| Source, proof and findings review | 10:04:44–10:12:53, 10:19:12–10:29:44, 10:31:27–10:34:53 | 22m 07s | 0.369 |
| Build, layout, reproduction and packaging | 10:16:35–10:19:12, 10:29:44–10:31:27, 10:34:53–10:37:00 | 6m 27s | 0.108 |

The measurement excludes the earlier research and draft reviews, subsequent separation into per-paper release directories, Git transport and post-upload verification. Per-phase token telemetry was unavailable. No token counts have been inferred from file sizes.
