# Release 1.0.0 · 12 December 2026

**Protocol_A tracked author verification** · [Edition 2, November 13, 2026](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md) · [Annotated tag](https://github.com/elliotglazer/astra-6-3-math/tree/solovay-analysis-v1.0.0)

This release contains the complete TeX manuscript, PDF and supporting evidence. The annotated tag identifies the commit containing this record and [SHA256SUMS](../SHA256SUMS). The manifest covers the 13 other files in this project. The tag binds the manifest.

## V01 · Author review

The [project brief](../PROJECT.md) specifies T1 and T2. The review covered the title, abstract, main theorem, consequence for T1 and all seventeen sections of the assembled paper. [A01–A30](CLAIMS.md) records the applications. [F01–F05](FOUNDATIONS.md) give supporting arguments and [S01–S06](SOURCES.md) give the external theorem check and attribution boundary.

The release retains the claim of the consolidated draft with its consistency qualification. It includes the internal forcing recursion in §2.1, the local construction of indices in Lemma 4.2 and the clarifications in Proposition 14.1 and Lemma 15.2. The recheck included each use of the indices through the collapse argument, the preservation and projection of the generic extensions, the two comparison arguments, the internal choice sequence, and the external truth and regularity proofs. The changes and earlier objections are recorded in [R01–R13](FINDINGS.md). The last layout changes affect the PDF destinations and bibliography only.

This is tracked author verification of an AI-generated argument. There is no known unresolved required premise, source application or essential computation. Author checks remain fallible. No independent review, human endorsement or proof-assistant verification is claimed.

## V02 · Reproduce from the tag

Run these commands from inside `solovay-analysis/` in a clean checkout. Python uses only its standard library. In a shell where Python is named `python3`, substitute that executable.

```sh
git rev-parse 'solovay-analysis-v1.0.0^{commit}'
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

There is no numerical calculation, generated database, proof-search output or software oracle serving as a mathematical premise. The sentence is specified by (1.1)–(1.2) and the coding instructions of Lemma 1.2 and F01. The definitions by recursion on well-orders and models in the paper are mathematical constructions, including the internal recursions of §§8–9 and 15. The two scripts check distribution integrity and typesetting only.

## V03 · Builds and file checks

Python 3.12.14, Git 2.50.1.windows.1, MiKTeX 25.3, MiKTeX-pdfTeX 4.21 (pdfTeX 1.40.27), LaTeX2e 2024-11-01 patch level 2. The build used amsart 2.20.6, amsmath 2.17t, geometry 5.9, mathtools 1.31, microtype 3.2a, hyperref 7.01l and Latin Modern. The [build script](../scripts/build.py) sets `SOURCE_DATE_EPOCH=1797033600`, `FORCE_SOURCE_DATE=1` and `TZ=UTC` and uses `-no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error`. The expected epstopdf shell-escape notice is allowed explicitly. The manuscript has no EPS inputs.

| Paper | Pages | PDF bytes | TeX labels | Distinct labels used in references | Cited works |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Solovay analysis](../manuscript/solovay-analysis.pdf) | 39 | 670311 | 83 | 72 | 6 |

Two fresh builds produced identical bytes. SHA-256 digests of the final TeX and PDF respectively are

```text
21aad860e00bce18165636f6c0113a05826ddd24019973fe640d53543501b602
035595442d71ebca10adc6aaaaecace0b0373c74b1fce7ffef3658d7329e10ee
```

Different package versions or fonts may affect pagination and metadata. The final log is free of overfull boxes, duplicate destinations, missing characters and unresolved references. Poppler 26.11.0 was used for page renders and pypdf 6.21.4 for text and link inspection. All pages were inspected in page groups, with the revised last page checked separately. The named PDF links resolved, including the separate targets for (R) and (E). These are editorial inspections only.

## V04 · Labor record

One author agent, grouped by principal activity on 12 December 2026 UTC through the assembly checkpoint at 11:14:30. Intervals include tool calls. Agent-hours are elapsed hours for that agent, rounded to three decimals.

| Activity | UTC intervals | Elapsed | Agent-hours |
| --- | --- | ---: | ---: |
| Mathematical review, source and proof records | 10:46:30–10:53:15, 10:56:41–11:00:30, 11:01:34–11:06:00, 11:06:45–11:11:46 | 20m 01s | 0.334 |
| Mathematical additions and manuscript clarification | 10:53:15–10:55:25, 11:00:30–11:01:05 | 2m 45s | 0.046 |
| Build, layout and distribution preparation | 10:55:25–10:56:41, 11:01:05–11:01:34, 11:11:46–11:14:30 | 4m 29s | 0.075 |

This excludes the original research and drafting, unrelated releases, final manifest and tag operations, Git transport and post-upload verification. Per-phase token telemetry was unavailable. No token estimate was derived from the file sizes.
