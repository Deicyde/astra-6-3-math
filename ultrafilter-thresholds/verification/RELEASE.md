# Version 1.1.0 · 15 December 2026

**Protocol_A tracked author verification** · [Edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md) · [Tagged commit](https://github.com/elliotglazer/astra-6-3-math/tree/ultrafilter-thresholds-v1.1.0)

## V03 · Review and change of result

[Version 1.0.0, V01–V02](https://github.com/elliotglazer/astra-6-3-math/blob/101730c37d4215141ea732ffae597c8cf9f660e0/ultrafilter-thresholds/verification/RELEASE.md) is preserved at commit `101730c37d4215141ea732ffae597c8cf9f660e0`. Its [manifest](https://github.com/elliotglazer/astra-6-3-math/blob/101730c37d4215141ea732ffae597c8cf9f660e0/ultrafilter-thresholds/SHA256SUMS) records the original TeX and PDF hashes. Its review covered the original bounds. This version gives the exact unrestricted threshold over ZF.

The [complete manuscript](../manuscript/ultrafilter-thresholds.pdf) revises the abstract, introduction and Theorem 1.4 and adds §§12–14. The text of §§2–11 agrees with version 1.0.0. The [proof inventory](CLAIMS.md) traces U01–U51 to [T1–T4](../PROJECT.md). The [background arguments](FOUNDATIONS.md), [source checks](SOURCES.md) and [findings](FINDINGS.md) include the additional applications and their limitations.

The author checked the assembled argument after restricting Lemma 13.1 to successors of regular cardinals (R24), including the diagram interpretation at $d=2$, uniform descent without countable choice, the two successive covers, the guessing and preservation lemmas, the limit interpretation, name evaluation and comparisons over finite Cohen prefixes. The check reexamined the uses of Lemmas 3.1, 5.1, 6.3 and 9.2–9.3, Proposition 5.2, the upper bound in Theorem 2.1, and the consequences in §1 and the abstract. No known required mathematical or source check remains open.

The review is informal author verification of an AI-generated manuscript. There is no independent peer review or formal verification claim. The strict lower bounds assume consistency of ZF. For unrestricted sentences through $D_d$ with $d\ge2$ over ZF + DC the result remains the interval $[d+2,d+3]$. For (1.1) the result is exact over both bases.

## V04 · Reproduction

From the directory `ultrafilter-thresholds/` at the tag, with Python 3.12 and a pdfLaTeX installation available, run

```sh
git rev-parse 'ultrafilter-thresholds-v1.1.0^{commit}'
python scripts/verify.py
python scripts/build.py
python scripts/build.py --check-bytes
```

Python 3.12.14 and MiKTeX-pdfTeX 4.21 (MiKTeX 25.3) were used. The build copies only the single source into a fresh directory under `build/`, disables shell escape and runs three passes. It sets `SOURCE_DATE_EPOCH=1797292800`, `FORCE_SOURCE_DATE=1` and `TZ=UTC`. The last command is optional for other environments. Changes to installed fonts, packages and engines can change PDF bytes. The standard build leaves the delivered file untouched. Maintainers can install a new build with `--install` and regenerate the list with `python scripts/verify.py --write-manifest` after reviewing changes.

The final build produced 49 pages, 751393 bytes. A second clean build agreed byte for byte. All 49 pages were inspected as rendered images. After R24 only the images of pp. 42–43 changed. Both were inspected again. The [manifest](../SHA256SUMS) records the SHA-256 digests of all 13 other files, including the TeX, PDF, scripts and records. The annotated tag binds the manifest itself. The checker verifies hashes, inventory, local file links, TeX references, citation keys and the PDF envelope. It does not decide the truth of the mathematical statements. No computation is used as evidence for a mathematical inference.
