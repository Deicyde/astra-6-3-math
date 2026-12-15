# An open manifold with exactly $\aleph_1$ smooth structures up to diffeomorphism

[**Read the paper (PDF)**](manuscript/smoothings-and-vaught.pdf) · [TeX source](manuscript/smoothings-and-vaught.tex) · [Verification record](verification/RELEASE.md)

**v1.3.0 · 15 December 2026 · AI-generated research preprint**

Can a connected manifold have strictly more than countably many and strictly fewer than continuum many smooth structures, counted up to arbitrary diffeomorphism? This paper proposes a **yes** answer to [MathOverflow 474243](https://mathoverflow.net/questions/474243/must-the-number-of-smooth-structures-be-countable-or-continuum) whenever the continuum hypothesis fails.

For every integer $n\ge 11$ we construct a single simply connected open subset of $\mathbb R^n$ with exactly $\aleph_1$ classes. The count includes every smoothing of the underlying topological space. The possible counts on simply connected open subsets in each of these dimensions are exactly the positive integers, $\aleph_0$, $\aleph_1$ and $2^{\aleph_0}$, with the last two coinciding under CH.

## Why this matters under CH

Under CH, the diffeomorphism types can be put in bijection with the reals. **No Borel map can assign a different type to each real.** The obstruction is *thinness*. There is a Cantor set of atlas codes meeting every class, yet no Cantor set of pairwise inequivalent codes anywhere in the space.

* Every countable family of real-valued Borel invariants takes only countably many joint values. Some single joint value is shared by $\aleph_1$ types.
* Every Borel probability on codes gives full measure to a countable union of types. Every nonempty perfect set of codes contains a Cantor set of a single type.
* A set of representatives, one code per type, is null for every atomless Borel probability and meager relative to every perfect set. Under CH such a set has size continuum.

The new comparison in [Appendix B](manuscript/smoothings-and-vaught.pdf#page=30) makes the distinction concrete. For two manifolds of the same dimension, independent uniform choices in the construction give one type almost surely. On the second manifold a different law gives each type probability zero. On the first this is impossible. Under CH the two quotients have the same cardinality.

## Dimension and construction

**Why eleven dimensions?** The [earlier bound of 44](https://github.com/elliotglazer/astra-6-3-math/tree/smoothings-and-vaught-v1.1.0/smoothings-and-vaught) was lowered in [v1.2.0](https://github.com/elliotglazer/astra-6-3-math/tree/smoothings-and-vaught-v1.2.0/smoothings-and-vaught). A six-dimensional handlebody carries torsion in degree two. Taking its product with the five-sphere puts the torsion in degree seven. A second piece encodes the order in dimension four before thickening. Sections 4 and 5 prove that the required homeomorphisms on the two pieces can be made to agree along their common boundary. The least dimension for an uncountable thin quotient on a simply connected Euclidean open set is between **5 and 11**. Appendix B shows that Gompf’s end sums give a Cantor antichain on every nonempty connected open subset of $\mathbb R^4$. The extension to other four-manifolds has an embedding hypothesis. Keeping the seventh homology of this construction requires dimension at least **10**.

**How explicit is the example?** It has one end and $H_7(M;\mathbb Z)\cong\bigoplus_{\mathbb N}\mathbb Z/7$. Proposition 13 in Appendix C gives a uniform algorithm. It constructs a finite rational piecewise linear description on each unit grid cube and computes the squared distance from a rational point to the complement exactly. One can therefore decide which open or closed rational balls lie in $M$, even at tangency. The [Python example](scripts/balls.py) implements the last step given the finite list of local zero faces.

## How the proof works

Take a countable structure with a distinguished linearly ordered part $I$. Theorem 2 realizes the orbits of **all final segments** of $I$ under its automorphisms as the entire diffeomorphism quotient of a manifold. The second Pontryagin class of a smoothing is represented by a functional on seventh homology with values in $\mathbb F_7$. The associated cut lists exactly the subspaces in a nested family on which this functional is nonzero. A cut need not have a first point.

The infinitary counterexample to Vaught's conjecture by Ackerman, Freer and Knight supplies a thin model class with $\aleph_1$ types. Appendix A adapts the path method of [Conant, Freitag, Harrison-Trainor and Terry](https://hexagonmath.org/2612.01919v1) to obtain one countable structure with exactly that many cut orbits. The proof of this step is included. The end of §1 also gives a shorter conditional argument from the [new first-order preprint](https://hexagonmath.org/2612.02175v1) of Ackerman, Freer and Knight. The proofs of the stated theorems do not depend on that preprint.

Appendix B gives Borel reductions in both directions between cut equivalence and diffeomorphism on the atlas codes. In the example, diffeomorphism is analytic and fails to be coanalytic even on a compact Cantor family meeting every class. This conclusion holds even under CH.

## Reading and compiling the paper

The [source](manuscript/smoothings-and-vaught.tex) is a single `amsart` file for a 43-page paper. From the `manuscript` directory run `pdflatex smoothings-and-vaught.tex` until the cross-references stabilize. The bibliography, running heads and page numbers are included. No separate bibliography program or postprocessing is needed.

The introduction states the two main theorems and the thinness corollary. Sections 1–6 give the construction and classification. Section 7 gives the spectrum. The appendices treat the branch orbits, consequences of the Borel reductions and effective presentation, respectively. The [first version](https://github.com/elliotglazer/astra-6-3-math/tree/smoothings-and-vaught-v1.0.0/smoothings-and-vaught) remains available.

## Evidence

**Protocol_A tracked author verification** under [edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md). The transfer is an informal proof by ChatGPT. The [formal supplement](formal/README.md) incorporates and checks the authors’ Lean proof of the infinitary input V, including the particular sentence and model conditions used in Appendix C. The paper gives the ZFC implication from V for Theorem 1. The effective version uses the specified sentence. The author checked v1.3.0, including the new measure, category and dimension arguments. Section 7 specifies where countable choice enters the passage from maximal atlases to codes. [Additional model comments](verification/FINDINGS.md#f32-source-access-and-the-boundary) concern v1.2.0. The manifold theorem, the new consequences and the algorithms all lie outside the Lean check.

| Record | Contents |
| --- | --- |
| [Project](PROJECT.md) | Quantifiers, scope and foundations |
| [Claims](verification/CLAIMS.md) | 61 entries with proof dependencies |
| [Details](verification/DETAILS.md) | Supplementary proofs, including the infinite and noncompact steps |
| [Sources](verification/SOURCES.md) | Published statements, editions, corrections and application checks |
| [Findings](verification/FINDINGS.md) | Earlier versions, objections and resolutions |
| [Computations](verification/COMPUTATIONS.md) | Locked proof, controls, tools and reproduction |
| [Release](verification/RELEASE.md) | Review scope, tag, labor and [hashes](SHA256SUMS) |

From this directory run `python scripts/verify.py --negative-test` for integrity and damage detection. Run `python scripts/flags.py` for finite checks of the algebra and `python scripts/balls.py --self-test` for distance and tangency tests. Run `python scripts/test_balls.py` for the additional geometric and large-number checks. The [computation instructions](verification/COMPUTATIONS.md) give the separate Lean replay and PDF rebuild commands. These checks have distinct scopes.
