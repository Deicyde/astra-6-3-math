# Tightness and the Power Set axiom over Kripke–Platek set theory

[Read the paper · 12 pages](manuscript/kp-power-set.pdf) · [TeX](manuscript/kp-power-set.tex) · [Proof inventory](verification/CLAIMS.md) · [Release notes](verification/RELEASE.md)

For any fixed finite Kinna–Wagner level and any set of additional axioms of bounded quantifier complexity, consistency of KP with Power Set, that choice principle and the additional axioms implies non-tightness. The argument combines a definable enumeration with paired games. Appendix A proves the finite determinacy bound used in the construction.

## Verification and reproduction

[Release 1.0.1](https://github.com/elliotglazer/astra-6-3-math/tree/kp-power-set-v1.0.1/kp-power-set) · 12 December 2026 · **Protocol_A tracked author verification** under [edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md)

This AI-generated research manuscript has an author-maintained record of mathematical checks. Earlier same-family reviews covered prior drafts. There is no external peer-review or formal-verification claim.

| To inspect | Record |
| --- | --- |
| Exact statements, hypotheses and conventions | [Project brief](PROJECT.md) |
| Background proofs and literature | [Background arguments](verification/FOUNDATIONS.md) · [Source checks](verification/SOURCES.md) |
| Earlier objections and how they were handled | [Findings and draft history](verification/FINDINGS.md) |
| Reproduction, scope and versions | [Release record](verification/RELEASE.md) · [SHA-256 manifest](SHA256SUMS) |

From the repository root, with Python and pdfLaTeX on the path, run the following commands.

```sh
python kp-power-set/scripts/verify.py
python kp-power-set/scripts/build.py
```

The first command checks the release files. The second compiles the paper in a fresh directory under `kp-power-set/build/`. Neither command changes the manuscript.
