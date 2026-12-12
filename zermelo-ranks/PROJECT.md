# Bi-interpretability in Zermelo set theory with ranks

[Manuscript](manuscript/zermelo-ranks.pdf) · [TeX](manuscript/zermelo-ranks.tex) · [Proof inventory](verification/CLAIMS.md)

The metatheory is ZFC. The object theories use the first-order language of membership with equality. Tightness means equality of the deductive closures of any two bi-interpretable extensions in that same language. For theory witnesses we require fixed parameter-free interpretations and definable return isomorphisms, with the translated axioms provable. A pair of merely different models would not establish non-tightness.

## Targets and conventions

ZR is Zermelo theory with Infinity, Foundation, full Separation and the hierarchy through a containing rank for every set, without a choice axiom. Write $E_2$ for $\forall x\,\exists n\in\omega\;(x\in V_{\omega+n})$ and $T_2=\mathrm{ZR}+E_2$. The notation $V=V_{\omega+\omega}$ denotes this sentence. It does not require the height to exist as a set.

**ZA–ZB.** $T_2$ has incompatible recursively axiomatizable bi-interpretable extensions distinguished by a selector sentence. Mutually interpretable $\omega$-standard models of $T_2$ are isomorphic. Each of two distinct mutually interpretable transitive ZR models has height at least $\omega\cdot3$, attained by countable bi-interpretable examples of different theories. The lower bound allows interpretation parameters and any fixed finite dimension.

**ZC.** Theorem C concerns two classes of countable models, those satisfying $E_2$ with nonstandard integers and the transitive models of height $\omega\cdot3$. In each class obtain a countably infinite pairwise bi-interpretable family with different theories and another with a common theory and pairwise distinct isomorphism types. All satisfy failure of every internally indexed wellorderable-base Kinna–Wagner bound. The transitive families have one simultaneous finite witness. The paper also treats partial surjections.

For each standard $n$, the isomorphism matching the two copies of $V_{\omega+n}$ is unique among jointly definable ones. In the joint language of §16 its least ordinary quantifier depth lies between $n-C$ and $n+C$. The lower bound permits parameters, the upper bound needs none. The pure-language bound is for each fixed pair on the specified representatives. Depth counts nested quantifiers.

**ZD.** For each fixed positive integer $m$ obtain the pair and both families of countable transitive models of Theorem D. Internally $\kappa=\aleph_m$, $\mathrm{DC}_{<\kappa}$ holds, $\mathcal P(\kappa^+)\subseteq L$, and ordinal sequences of length below $\kappa^{++}$ in the model belong to its $L$. A $\kappa$-indexed family of pairs can lack a choice function. The exact power exponent is $\kappa$, with an ordinal base at the upper bound and one witness against all smaller wellorderable bases, also for partial surjections. The comparison starts at $V_{\omega+m+2}$. The preliminary forcing works over $L$ at any uncountable regular $\kappa$ there. The countable collapse preserves the stated internal sentences.

Power tables start at the base, use power sets at successors and unions at limits. A bound requires a table through its exponent. The actual constructions use quotients by definable equivalence relations, ground codes for names, and labels addressed by the slots' ordinal enumeration. Interpretations and returns are in pure membership. No generic object is a named parameter of a final theory.

## Scope and release

The foundational premises are classical first-order reasoning and the axioms of ZFC in the metatheory. The argument assumes neither a transitive set model of ZFC nor a determinacy or large cardinal axiom. [Background arguments](verification/FOUNDATIONS.md) and [source inventory](verification/SOURCES.md) specify the trust boundary.

The release destination is [elliotglazer/astra-6-3-math](https://github.com/elliotglazer/astra-6-3-math/tree/zermelo-ranks-v1.0.1/zermelo-ranks), directory `zermelo-ranks/`, tag `zermelo-ranks-v1.0.1`. Scope is the complete manuscript and its verification record. No correspondence, private reviewer transcripts, earlier alternative papers or third-party source files are included. No separate redistribution license is granted.

There is no essential software computation. The [finite identity check](scripts/check-labels.js), [build](scripts/build.py) and [verification script](scripts/verify.py) are described in the [release record](verification/RELEASE.md). The [findings ledger](verification/FINDINGS.md) separates earlier reviews from the checks on the tagged text.
