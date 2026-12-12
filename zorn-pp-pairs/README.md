# Zorn’s lemma and the Partition Principle without choice for pairs

[Read the paper · 16 pages](manuscript/zorn-pp-pairs.pdf) · [TeX](manuscript/zorn-pp-pairs.tex) · [Proof inventory](verification/CLAIMS.md) · [Release notes](verification/RELEASE.md)

**Theorem.** ZFC proves that there is a countable transitive model of

$$
\mathsf{ZF}^{-}+\mathsf{Zorn}+\mathsf{PP}+\neg\mathsf{AC}_2.
$$

Here ZF⁻ omits Power Set and includes full Separation and Collection. The Partition Principle gives an injection in the reverse direction of every surjection. A family of two-element sets in the model has no choice function.

One example explains the distinction. In the construction, a map $c$ takes upper vectors to distinct basis vectors. An unordered pair $\{x,y\}$ of distinct inputs can be sent injectively to the ordered pair $(c(x)+c(y),0)$. The sum recovers both inputs without distinguishing either one. Sections 7–8 give the argument for arbitrary surjections. Section 9 extracts the transitive model in the ground, and Appendix A supplies the forcing details.

## Verification and reproduction

[Version 1.0.0](https://github.com/elliotglazer/astra-6-3-math/tree/zorn-pp-pairs-v1.0.0/zorn-pp-pairs) · 12 December 2026 · **Protocol_A tracked author verification** under [edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md)

This AI-generated manuscript has been checked by its author. There is no independent peer-review or formal-verification claim.

| Record | Contents |
| --- | --- |
| [Project brief](PROJECT.md) | Target, assumptions and conventions |
| [Proof inventory](verification/CLAIMS.md) | Claim dependencies, proof locations and checks |
| [Foundations](verification/SOURCES.md) | Background facts and trust boundary |
| [Findings](verification/FINDINGS.md) | Questions raised during review and their resolutions |
| [Release record](verification/RELEASE.md) | Environment, reproduction, scope and limitations |
| [SHA-256 manifest](SHA256SUMS) | File digests for the tagged release |

From the repository root with Python 3.9 or newer and pdfLaTeX available, run

```sh
python zorn-pp-pairs/scripts/verify.py
python zorn-pp-pairs/scripts/build.py
```

The first command checks the release files. The second builds a new PDF under `zorn-pp-pairs/build/`, leaving the distributed copy unchanged.
