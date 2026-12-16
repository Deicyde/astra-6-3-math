# Version 1.0.0 · 15 December 2026

**Protocol_A tracked author verification** · [Edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md) · [Tagged commit](https://github.com/elliotglazer/astra-6-3-math/tree/countable-covers-v1.0.0)

## V01 · Review

Read the assembled six-page [paper](../manuscript/countable-covers.pdf), including the title, abstract, Theorems 1.1 and 1.2, the change of Boolean algebra in §§2–3, the full recursion in §4, the product construction in §5 and both corollaries. The [claim inventory](CLAIMS.md) traces A01–A15 to T1–T3 of [the brief](../PROJECT.md). The [supporting arguments](FOUNDATIONS.md), [source record](SOURCES.md) and [findings](FINDINGS.md) record the proof checks, scope and changes. No unresolved premise, necessary source check or mathematical computation remains. These are informal author checks of an AI-generated manuscript. No independent peer review or formal verification is claimed.

## V02 · Reproduction

From the directory `countable-covers/` at the tag, with Python 3.12 and a pdfLaTeX installation available, run

```sh
git rev-parse 'countable-covers-v1.0.0^{commit}'
python scripts/verify.py
python scripts/build.py
python scripts/build.py --check-bytes
```

Python 3.12.14 and MiKTeX-pdfTeX 4.21 (MiKTeX 25.3) were used. The build copies only the single source into a fresh directory under `build/`, disables shell escape and runs three passes. It sets `SOURCE_DATE_EPOCH=1797292800`, `FORCE_SOURCE_DATE=1` and `TZ=UTC`. The last command is optional for other environments. Changes to installed fonts, packages and engines can change PDF bytes. The standard build leaves the delivered file untouched. Maintainers can install a new build with `--install` and regenerate the list with `python scripts/verify.py --write-manifest` after reviewing changes.

The final build produced six pages, 328329 bytes. A second clean build agreed byte for byte. All six pages were inspected as rendered images. The [manifest](../SHA256SUMS) records the SHA-256 digests of all 13 other files, including the TeX, PDF, scripts and records. The annotated tag binds the manifest itself. The checker verifies hashes, inventory, local file links, TeX references, citation keys and the PDF envelope. It does not decide the truth of the mathematical statements. No computation is used as evidence for a mathematical inference.
