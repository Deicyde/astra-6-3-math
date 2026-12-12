# Project scope

**Version 1.0.0 · 12 December 2026**

The object under review is the 11 December paper [The Baire property and dependent choice of length $\omega_1$](manuscript/Baire_property_and_dependent_choice.pdf) and its [standalone TeX](manuscript/Baire_property_and_dependent_choice.tex). This file sets the scope. See the [inventory](verification/CLAIMS.md) for the proof checks.

## Questions and quantifiers

**T1.** Starting from $\operatorname{Con}(\mathrm{ZF})$, obtain consistency of ZF with the Baire property for every set of reals and full $\mathrm{DC}_{\omega_1}$. For every nonempty set $X$ and relation $R\subseteq X^{<\omega_1}\times X$ total on the first coordinate, one play $x:\omega_1\to X$ must satisfy $R(x\upharpoonright \xi,x(\xi))$ at every $\xi<\omega_1$. This includes the entire prior history at countable limits. Section 8 also treats definable global rules.

**T2.** From the same consistency hypothesis, obtain consistency of ZFC with the Baire property for every boldface projective subset of the reals and meagerness of the union of every $\omega_1$-indexed family of meager sets. The meager sets need not be coded or definable. The two target models can differ.

These are the assertions in [Judah–Shelah, Theorems 1.1–1.2](https://shelah.logic.at/files/94693/446.pdf#page=3). The project supplies a new argument. Their [retracted proof](https://doi.org/10.1007/s11856-020-2083-z) carries no evidentiary weight.

**T3.** The common sufficient assertion is Theorem 1.1. Over a ZFC ground $W$, construct a set-sized complete ccc Boolean algebra whose generic extension $V$ satisfies $\operatorname{add}(\mathcal M)>\omega_1$ and Baire regularity for each subset of $2^\omega$ definable with finitely many ordinals and a sequence of ordinals of length $\omega_1$. This is a scheme, with a uniform set-satisfaction formulation at arbitrary ranks as explained after the theorem. The intended models are $K=L(\mathcal P(\omega_1)^V)$ inside $V$ for T1 and $V$ for T2.

**T4.** Corollary 6.3 concerns a fixed tree rank $i<\omega_2^W$, $\beta\le i$, and any ground set of embeddings $f_t=k_t j_t$ of $H=B_\beta\otimes\mathbb C$ into $B_i$ as in §3. It asserts ccc of the finite-support product of the fixed quotients in the $H$-extension. Arbitrary mixed Cohen quotients being Knaster is outside the claim.

## Conventions and boundaries

* The reals are represented in Cantor space with its basic clopen cylinders. A Baire witness is an open code and countably many closed nowhere dense tree codes covering the error. See S16 for passage to the real line.
* Stronger conditions are smaller. Embeddings are complete and unital. The upper projection is the least subalgebra element above the given condition. The quotient retains positive ground elements with projection in the indicated filter.
* The recursion runs through $\omega_2^W$ rounds. Trees have $\omega_1^W$ neighbors of each oriented type, and each product has $\omega_1^W$ slots. A single countable exceptional set bounds every vertex action of one presentation. Supports at products and tree tests are finite. At a limit the bounded union is dense. No uniform size bound on the complete algebras is imposed.
* The proof uses ordinary classical set theory and its syntactic interpretation of consistency. There are no extra conditional hypotheses, inaccessible cardinals, transitive set model assumptions or computational axioms. Results cited and elementary bridges are itemized in [SOURCES.md](verification/SOURCES.md).
* There is no search output, numerical certificate or essential mathematical computation. The only code, [check.py](verification/check.py), verifies release integrity and optionally compares a fresh typesetting with the PDF. Its limitations and invocation are in [RELEASE.md](verification/RELEASE.md).

## Release

The authorized destination is the private GitHub repository [elliotglazer/astra-6-3-math](https://github.com/elliotglazer/astra-6-3-math), branch main, directory `baire-dc/`, tag `baire-dc-v1.0.0`. No change of visibility, separate posting, outside submission, authorship assignment or license grant accompanies the upload. Only the paper, checks and relevant research records are included. The release excludes conversations, credentials, private working material and copies of third-party publications.
