# Pairing, halving and doubling infinite sets in ZF

[Read the paper · 44 pages](manuscript/evenness.pdf) · [TeX](manuscript/evenness.tex) · [Proof inventory](verification/CLAIMS.md) · [Findings](verification/FINDINGS.md)

For each infinite set $X$, consider three possible requirements.

| Principle | Requirement on $X$ |
| --- | --- |
| Strong evenness (SE) | $X$ is in bijection with $2\times X$. |
| Moderate evenness (ME) | $X$ is in bijection with $2\times Y$ for some set $Y$. |
| Weak evenness (WE) | $X$ has a partition into pairs. |

ZF proves $\mathsf{SE}\Rightarrow\mathsf{ME}\Rightarrow\mathsf{WE}$. Theorem 1.1 separates both implications in pure ZF. Assuming the consistency of ZF, each of the following theories is consistent.

$$
\mathsf{ZF}+\mathsf{DC}+\mathsf{WE}+\neg\mathsf{ME}
\qquad\qquad
\mathsf{ZF}+\mathsf{ME}+\neg\mathsf{SE}.
$$

Part I answers the [universal pairing question](https://mathoverflow.net/questions/69461/). The model retains dependent choice. Its witness is a family of pairs indexed by rows. A change of odd parity in a row can still be made compatibly with any given condition, even after adding pairings for arbitrary sets.

Parts II and III answer the [halving versus doubling question](https://mathoverflow.net/questions/516973/). Part II constructs group actions in which a moving orbit type occurs exactly $2^h$ times at the end of a tower of height $h$. This finite count obstructs doubling. Part III uses pure sets to realize the witness and constructs halvings for all infinite sets. The passage from names to actual group actions is in §§14–18. Corollary 19.3 identifies a countable family without a choice function in this model.

## Verification

[Version 1.0.0](https://github.com/elliotglazer/astra-6-3-math/tree/evenness-v1.0.0/evenness) · 12 December 2026 · **Protocol_A tracked author verification** under [framework edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md)

This AI-generated paper has been checked by its author. It has no independent review or proof-assistant certification. The algebra checks are supplementary. Both consistency arguments are mathematical proofs in the manuscript.

| Record | Purpose |
| --- | --- |
| [Project brief](PROJECT.md) | Targets and scope |
| [Claim inventory](verification/CLAIMS.md) | Proof locations, dependencies and checks of the applications |
| [Sources](verification/SOURCES.md) | Foundations, published comparisons and research background |
| [Findings](verification/FINDINGS.md) | Objections, changes and rechecks by version |
| [Release record](verification/RELEASE.md) | Review scope, reproduction and limitations |
| [SHA-256 manifest](SHA256SUMS) | Digests of the twelve release files in this directory tree |

From the repository root, use Python 3.10 or later. The second command also needs pdfLaTeX and builds in a temporary directory.

```sh
python evenness/scripts/verify.py
python evenness/scripts/verify.py --build
```
