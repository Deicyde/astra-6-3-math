# Source applications

[Claims](CLAIMS.md) · [Background arguments](FOUNDATIONS.md) · [Findings](FINDINGS.md) · [TeX bibliography](../manuscript/solovay-analysis.tex)

Reviewed 12 December 2026. The external proof input is S01. S02–S05 document provenance. The proof does not assume a result merely from an abstract, preprint, website, earlier model answer or an inaccessible journal text.

## S01 · Inaccessibility in L and Jensen covering

Thomas Jech, [*Set Theory*, Third Millennium Edition, revised and expanded](https://doi.org/10.1007/3-540-44761-X), Springer Monographs in Mathematics, Springer, Berlin, 2003, chapter 18, “Large Cardinals and L”. Checked the published chapter text at [Corollary 18.3, p. 312](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/18-large_cardinals_and_L.pdf#page=2) including its standing hypothesis, and [Theorem 18.30, p. 329](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/18-large_cardinals_and_L.pdf#page=19). The publisher's edition and chapter pagination agree. The search for applicable errata to these two statements found none. No claim about unrelated parts of the book is needed.

In a ZFC universe, existence of the sharp for $L$ makes its ambient uncountable cardinals inaccessible in $L$. In the absence of the sharp, Jensen's theorem permits a constructible superset of any uncountable set of ordinals with cardinality preserved **as measured in the applying universe**. We use neither a covering assertion for a countable set without padding nor a general assertion for a universe without Choice. The proofs of the two textbook results are external to the release.

**S01(a) · Proposition 1.3, A03.** Apply both results internally to $K=\mathrm{HOD}$, a ZFC model with the same $L$ by F02. The guard excluding a countable ZFC level excludes any inaccessible in $L$ by the hull argument. Thus $K$ cannot have the sharp. The cofinal sequence in the chosen $\delta$ belongs to $K$. Adjoin the ordinals below $\omega_1^K$ to its range. The cover has size $\omega_1^K$ in $K$, so cutting it back to $\delta$ gives a constructible cofinal set whose order type is strictly below $\omega_2^K$. That ordinal bound is independent of the real and the threshold. Proposition 2.1 uses the easier case of the same bound with the ground itself constructible.

**S01(b) · Lemma 5.3, A11.** Apply the same statements in the preliminary extension $W$, which has ZFC by Lemma 3.2 and the original ordinals and constructible levels by §2.1. Its ground satisfies (2.1), so again the sharp cannot exist. The range of the new lower lengths on $I_\mu$ has size at most $|d_\mu|^W$. Pad it by $\omega_1^W=(b^+)^L$. Both are still strictly below the preserved singular limit cardinal $\mu$. Cut the cover down to $\mu$. Eventually the preserved regular $\beta$ on the support exceeds its size, measured in $W$. The supremum of successors of the covered ordinals below $\beta$ is strictly below $\beta$ and strictly above $h(\beta)$. This function is constructed in $L$ using the cover and the support, and belongs to $L_{\mu^+}$ by F02. The argument never infers a size equality between the inner and outer cardinals. R01 records the replacement of the earlier source pointer.

## S02 · Class forcing

* Carolin Antos and Victoria Gitman, [*Modern class forcing*](https://victoriagitman.github.io/files/ClassForcing.pdf), author copy consulted on the review date, Theorems 3.3 and 4.2, pp. 6 and 8. The relevant discussion is preservation without Power Set and Stanley's forcing theorem. This is a background reference.
* Peter Holy, Regula Krapf and Philipp Schlicht, [*Characterizations of pretameness and the Ord-cc*](https://doi.org/10.1016/j.apal.2018.04.002), *Annals of Pure and Applied Logic* **169** (2018), 775–802. Consulted the [revised author text](https://www.dmg.tuwien.ac.at/holy/Pretameness_revised.pdf), §2, Theorem 2.4 and the supporting-set construction beginning on p. 7. The theorem as stated there uses a countable transitive model. The publication record was checked for attribution.

**Use.** §2.1, A05. The release proves the atomic recursion by a first-order predicate with set witnesses, then gives the quotient, preservation and fixed-formula arguments with F03. It proves Power Set separately in Lemma 3.2 and Proposition 10.1. It takes no extension to ill-founded grounds on the authority of either reference.

## S03 · Singular indices

Sy D. Friedman, [*A simpler proof of Jensen's coding theorem*](https://doi.org/10.1016/0168-0072%2894%2990067-1), *Annals of Pure and Applied Logic* **70** (1994), 1–16. Consulted [arXiv:math/9211204v1](https://arxiv.org/pdf/math/9211204), 24 November 1992, §4, pp. 13 and 16–18 of the preprint, for the coherent-club comparison. These are preprint page numbers. No equality of the two versions' pagination or proofs is assumed.

**Use.** A09, A11, A12 and A17. Lemma 4.2 replaces the former use of global square and the local computability of its values. Its proof is internal to the special ground (2.1). In particular no statement about fine structure or the absoluteness of a square recursion at an unverified level is a premise.

## S04 · Delays in coding

Sy D. Friedman, [*Coding without fine structure*](https://doi.org/10.2307/2275573), *Journal of Symbolic Logic* **62** (1997), 808–815. Consulted [arXiv:math/9509208v1](https://arxiv.org/pdf/math/9509208), 1 September 1995, pp. 1 and 3, for the coding-delay idea. The publication data agree with the journal entry. The application of covering is sourced separately in S01. The height tests, domination, actual marker rules, simultaneous extension and decoding used here are in §§5–6 and 9, A10–A12 and A17. No general coding theorem is invoked.

## S05 · Earlier collapse comparison

Dmytro Taranovsky, [*Perfect subset property for co-analytic sets in ZF without Power Set*](https://taranovsky.github.io/other/PerfectSubsetsAndZFC.html), online note, 2004, revision of 20 February 2005. Read the argument using the product collapse and the paragraph on further questions. It motivates the comparison in §2. Proposition 2.1 proves the obstruction for the indicated set-stage reals directly. The note supplies no regularity or consistency inference to the present proof.

## S06 · Uncited routine facts

[F01–F05](FOUNDATIONS.md) give the logic and coding arguments, inner-model, size and condensation facts, elementary forcing and Boolean facts, reflection and closure calculations, and the category, measure and tree facts. The consumers are specified there and in A01–A30. All uses of ordinary choice in the construction are in the metatheory, in ZFC models, or in an explicitly well-orderable level where the needed set exists. In the final union the choice of a dependent sequence comes from Corollary 15.4 and the scheduled realization, with parameters, in §16.
