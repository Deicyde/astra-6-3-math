# An ordinal analysis of full second-order arithmetic $Z_2$

[**Read the paper**](manuscript/Z2.pdf) · [Standalone TeX](manuscript/Z2.tex) · [Verification record](verification/RELEASE.md)

**v1.0.0 · 12 December 2026 · Research manuscript for review**

How much of a combinatorial well-order does a single proof require? The starting objects are finite triangles of natural numbers. A move deletes the last vertex or replaces a final portion by consecutive copies of a block. A minimum rule sets the entries between copies. The choices, legal histories and comparison can all be specified before a language of arithmetic is chosen.

The manuscript identifies the order type of the histories with the ordinary proof-theoretic ordinal of $Z_2$. It gives primitive recursive embeddings in both directions between this order and the fourth Bashicu matrix system (BM4). [Goucher](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) established the BM4 equality for full arithmetic. The [finite-row project of hzy](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/tree/837d7d02f96a1955b1a72ae97658fa267fb45a3b/bms-bounds) established the corresponding ordinal equalities for the comprehension fragments. The paper gives direct arguments, including the distinction between a numerical equality of suprema and provability for a specified presentation.

For $n\geq 1$, the paper proves that $\Pi^1_n\text{-}\mathrm{CA}_0$ proves termination from a given triangle exactly when its height is at most $n+1$. Every fixed width at that height is allowed. The next seed has all positive widths of the preceding row bound as immediate choices. The fragment cannot prove their simultaneous termination. The same transition appears in the classification of provably total functions by lengths of plays.

## Where to check the arguments

| Question | Manuscript | Claim records |
| --- | --- | --- |
| How do triangles give two orders, and why are the bounds exact? | [§§1–4](manuscript/Z2.tex#L147) and [§9](manuscript/Z2.tex#L2047) | C01–C07, C11–C12 |
| How is a single bound chosen from a proof before the next challenge? | [§§5–9](manuscript/Z2.tex#L1138) | C08–C12 |
| What can be computed, and how does the converse work? | [§§10–11](manuscript/Z2.tex#L2295) | C13–C15 |
| Why does one further level of comprehension change the row bound? | [§§12–15](manuscript/Z2.tex#L2788), [Appendix A](manuscript/Z2.tex#L8263) and [§§16–17](manuscript/Z2.tex#L3975) | C16–C28 |
| Which reductions terminate, and what is the output? | [§18](manuscript/Z2.tex#L5061) and [§§19–23](manuscript/Z2.tex#L5477) | C29–C34 |
| What happens at higher types and on signed inputs? | [§§24–29](manuscript/Z2.tex#L6257) and [§30](manuscript/Z2.tex#L7725) | C35–C48 |
| What does the comparison in Arai's version 4 show? | [Appendix B](manuscript/Z2.tex#L8921) | C49 |
| Which statements have formal evidence? | [§31](manuscript/Z2.tex#L8049) | C50. C51 covers the opening claims. |

## Verification and scope

**Protocol_A tracked author verification** under [edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md). This AI-generated manuscript contains informal mathematical proofs and a supplementary Lean development. The author review includes the objections and repairs in the records below. No independent review of this release or end-to-end formalization is claimed.

* [Project and conventions](PROJECT.md) · [Claim inventory](verification/CLAIMS.md) · [Source applications](verification/SOURCES.md)
* [Findings and revisions](verification/FINDINGS.md) · [Computation guide](verification/COMPUTATIONS.md) · [Release record](verification/RELEASE.md) · [File hashes](SHA256SUMS)

For local verification run the following commands from this directory.

```sh
python -B verification/check.py --negative
python -B verification/check.py --negative --rebuild
```

The first checks the files and transcripts and exercises deliberately invalid inputs. The second also rebuilds the article with pdfLaTeX and compares every page using Poppler. To compile and replay the Lean proofs use [E01–E05](verification/COMPUTATIONS.md). The [standalone reduction](verification/lean/Pivot) needs only the Lean core library. The [ordinal adapters](verification/lean/Ordinal) also need the pinned external projects.
