# Bi-interpretability in Zermelo set theory with ranks

[Read the paper · 54 pages](manuscript/zermelo-ranks.pdf) · [TeX](manuscript/zermelo-ranks.tex) · [Proof inventory](verification/CLAIMS.md) · [Release notes](verification/RELEASE.md)

Zermelo set theory with ranks is non-tight even under exhaustion by the levels $V_{\omega+n}$ for internal natural numbers $n$. The exhausted examples require nonstandard integers. The minimum height for distinct mutually interpretable transitive models is $\omega\cdot3$. The paper also gives equal-theory families, sharp quantifier-depth bounds and examples with dependent choice.

## Verification and reproduction

[Release 1.0.0](https://github.com/elliotglazer/astra-6-3-math/tree/zermelo-ranks-v1.0.0/zermelo-ranks) · 12 December 2026 · **Protocol_A tracked author verification** under [edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md)

This AI-generated research manuscript has an author-maintained record of mathematical checks. Earlier same-family reviews covered prior drafts. There is no external peer-review or formal-verification claim.

| To inspect | Record |
| --- | --- |
| Exact statements, hypotheses and conventions | [Project brief](PROJECT.md) |
| Background proofs and literature | [Background arguments](verification/FOUNDATIONS.md) · [Source checks](verification/SOURCES.md) |
| Earlier objections and how they were handled | [Findings and draft history](verification/FINDINGS.md) |
| Reproduction, scope and versions | [Release record](verification/RELEASE.md) · [SHA-256 manifest](SHA256SUMS) |

From the repository root, with Python, Node.js and pdfLaTeX on the path, run the following commands.

```sh
python zermelo-ranks/scripts/verify.py
python zermelo-ranks/scripts/build.py
```

The first command checks the release files and the local binary identities, including a negative control. The second compiles the paper in a fresh directory under `zermelo-ranks/build/`. Neither command changes the manuscript.
