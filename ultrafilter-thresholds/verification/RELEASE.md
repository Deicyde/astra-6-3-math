# Version 1.0.0 · 15 December 2026

**Protocol_A tracked author verification** · [Edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md) · [Tagged commit](https://github.com/elliotglazer/astra-6-3-math/tree/ultrafilter-thresholds-v1.0.0)

## V01 · Review

The [paper](../manuscript/ultrafilter-thresholds.pdf) combines the projective and finite-type constructions. The author checks cover the assembled text, including Theorems 1.1–1.2, Propositions 1.3 and 1.5, Corollary 1.4, the upper bound, both descriptions of the projective obstruction, the forcing models and the higher-type transfers. The [inventory](CLAIMS.md) traces U01–U35 to [T1–T3](../PROJECT.md). The [supporting proofs](FOUNDATIONS.md), [published inputs](SOURCES.md) and [findings](FINDINGS.md) give the details. The last check compared each announced threshold and the abstract with the hypotheses, syntax, transfers and consistency arguments. No known required mathematical or source check is outstanding.

The review is informal author verification of an AI-generated manuscript. There is no independent peer review or formal verification claim. The strict lower bounds assume consistency of ZF. In particular the exact higher-type results concern the two-block fragments specified in (1.1).

## V02 · Reproduction

From the directory `ultrafilter-thresholds/` at the tag, with Python 3.12 and a pdfLaTeX installation available, run

```sh
git rev-parse 'ultrafilter-thresholds-v1.0.0^{commit}'
python scripts/verify.py
python scripts/build.py
python scripts/build.py --check-bytes
```

Python 3.12.14 and MiKTeX-pdfTeX 4.21 (MiKTeX 25.3) were used. The build copies only the single source into a fresh directory under `build/`, disables shell escape and runs three passes. It sets `SOURCE_DATE_EPOCH=1797292800`, `FORCE_SOURCE_DATE=1` and `TZ=UTC`. The last command is optional for other environments. Changes to installed fonts, packages and engines can change PDF bytes. The standard build leaves the delivered file untouched. Maintainers can install a new build with `--install` and regenerate the list with `python scripts/verify.py --write-manifest` after reviewing changes.

The final build produced 38 pages, 665481 bytes. A second clean build agreed byte for byte. All 38 pages were inspected as rendered images. The [manifest](../SHA256SUMS) records the SHA-256 digests of all 13 other files, including the TeX, PDF, scripts and records. The annotated tag binds the manifest itself. The checker verifies hashes, inventory, local file links, TeX references, citation keys and the PDF envelope. It does not decide the truth of the mathematical statements. No computation is used as evidence for a mathematical inference.
