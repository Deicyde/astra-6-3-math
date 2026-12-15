# An open manifold with exactly $\aleph_1$ smooth structures up to diffeomorphism

[**Read the paper (PDF)**](manuscript/smoothings-and-vaught.pdf) · [TeX source](manuscript/smoothings-and-vaught.tex) · [Verification record](verification/RELEASE.md)

**v1.2.1 · 15 December 2026 · AI-generated research preprint**

Can a connected manifold have strictly more than countably many and strictly fewer than continuum many smooth structures, counted up to arbitrary diffeomorphism? This paper proposes a **yes** answer to [MathOverflow 474243](https://mathoverflow.net/questions/474243/must-the-number-of-smooth-structures-be-countable-or-continuum) whenever the continuum hypothesis fails.

For every integer $n\ge 11$ we construct a single simply connected open subset of $\mathbb R^n$ with exactly $\aleph_1$ classes. The count includes every smoothing of the underlying topological space. The possible counts on simply connected open subsets in each of these dimensions are exactly the positive integers, $\aleph_0$, $\aleph_1$ and $2^{\aleph_0}$, with the last two coinciding under CH.

**What changed in v1.2.1?** The bound remains **11**. This revision expands the handle argument in Lemma 7 and states the relative realization theorem used in §5.1. It also proves that the valid atlas codes form a Polish space, specifies the sign test in Appendix C and fixes the distance program for large rational numbers. The [author’s audit](verification/FINDINGS.md#f27-the-rim-of-the-two-handle) records the objections and repairs.

**Why eleven dimensions?** The [earlier bound of 44](https://github.com/elliotglazer/astra-6-3-math/tree/smoothings-and-vaught-v1.1.0/smoothings-and-vaught) was lowered in [v1.2.0](https://github.com/elliotglazer/astra-6-3-math/tree/smoothings-and-vaught-v1.2.0/smoothings-and-vaught). A six-dimensional handlebody carries torsion in degree two. Taking its product with the five-sphere puts the torsion in degree seven. A second piece encodes the order in dimension four before thickening. Sections 4 and 5 prove that the required homeomorphisms on the two pieces can be made to agree along their common boundary. We do not know the least possible dimension.

**How explicit is the example?** It has one end and $H_7(M;\mathbb Z)\cong\bigoplus_{\mathbb N}\mathbb Z/7$. Proposition 13 in Appendix C gives a uniform algorithm. It constructs a finite rational piecewise linear description on each unit grid cube and computes the squared distance from a rational point to the complement exactly. One can therefore decide which open or closed rational balls lie in $M$, even at tangency. The [Python example](scripts/balls.py) implements the last step given the finite list of local zero faces.

## How the proof works

Take a countable structure with a distinguished linearly ordered part $I$. Theorem 2 realizes the orbits of **all final segments** of $I$ under its automorphisms as the entire diffeomorphism quotient of a manifold. The second Pontryagin class of a smoothing is represented by a functional on seventh homology with values in $\mathbb F_7$. The associated cut lists exactly the subspaces in a nested family on which this functional is nonzero. A cut need not have a first point.

The infinitary counterexample to Vaught's conjecture by Ackerman, Freer and Knight supplies a thin model class with $\aleph_1$ types. Appendix A adapts the path method of [Conant, Freitag, Harrison-Trainor and Terry](https://hexagonmath.org/2612.01919v1) to obtain one countable structure with exactly that many cut orbits. The proof of this step is included. The end of §1 also gives a shorter conditional argument from the [new first-order preprint](https://hexagonmath.org/2612.02175v1) of Ackerman, Freer and Knight. The proofs of the stated theorems do not depend on that preprint.

Appendix B gives Borel reductions in both directions between cut equivalence and diffeomorphism on the atlas codes. In the example, diffeomorphism is analytic and fails to be coanalytic even on a compact Cantor family meeting every class. This conclusion holds even under CH.

## Reading and compiling the paper

The [source](manuscript/smoothings-and-vaught.tex) is a single `amsart` file for a 38-page paper. From the `manuscript` directory run `pdflatex smoothings-and-vaught.tex` until the cross-references stabilize. The bibliography, running heads and page numbers are included. No separate bibliography program or postprocessing is needed.

The introduction states both main theorems. Sections 1–6 give the construction and classification. Section 7 gives the spectrum. The appendices treat the branch orbits, Borel reductions and effective presentation, respectively. The [first version](https://github.com/elliotglazer/astra-6-3-math/tree/smoothings-and-vaught-v1.0.0/smoothings-and-vaught) remains available.

## Evidence

**Protocol_A tracked author verification** under [edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md). The transfer is an informal proof by ChatGPT. The [formal supplement](formal/README.md) incorporates and checks the authors’ Lean proof of the infinitary input V, including the particular sentence and model conditions used in Appendix C. The paper gives the ZFC implication from V for Theorem 1. The effective version uses the specified sentence. The author reviewed the revised argument. [Additional model comments](verification/FINDINGS.md#f32-source-access-and-the-boundary) concern v1.2.0. The Lean check does not cover the manifold theorem or the algorithms.

| Record | Contents |
| --- | --- |
| [Project](PROJECT.md) | Quantifiers, scope and foundations |
| [Claims](verification/CLAIMS.md) | 49 entries with proof dependencies |
| [Details](verification/DETAILS.md) | Supplementary proofs, including the infinite and noncompact steps |
| [Sources](verification/SOURCES.md) | Published statements, editions, corrections and application checks |
| [Findings](verification/FINDINGS.md) | Earlier versions, objections and resolutions |
| [Computations](verification/COMPUTATIONS.md) | Locked proof, controls, tools and reproduction |
| [Release](verification/RELEASE.md) | Review scope, tag, labor and [hashes](SHA256SUMS) |

From this directory run `python scripts/verify.py --negative-test` for integrity and damage detection. Run `python scripts/flags.py` for finite checks of the algebra and `python scripts/balls.py --self-test` for distance and tangency tests. Run `python scripts/test_balls.py` for the additional geometric and large-number checks. The [computation instructions](verification/COMPUTATIONS.md) give the separate Lean replay and PDF rebuild commands. These checks have distinct scopes.
