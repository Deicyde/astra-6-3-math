# Tightness and the Power Set axiom over Kripke–Platek set theory

[Manuscript](manuscript/kp-power-set.pdf) · [TeX](manuscript/kp-power-set.tex) · [Proof inventory](verification/CLAIMS.md)

The metatheory is ZFC. The object theories use the first-order language of membership with equality. Tightness means equality of the deductive closures of any two bi-interpretable extensions in that same language. For theory witnesses we require fixed parameter-free interpretations and definable return isomorphisms, with the translated axioms provable. A pair of merely different models would not establish non-tightness.

## Targets and conventions

**K1.** For each standard $s<\omega$ put $T_s=\mathrm{KP}+\mathrm{Power}+\mathrm{KWP}_s$. KP includes Infinity, bounded Separation and Collection, and full Set Induction with parameters. $\mathrm{KWP}_s$ uses injections into the $s$-fold power of an **ordinal**, with level zero the ordinal itself. For every external set $U$ of sentences contained in the Boolean closure of one standard prenex $\Sigma_k$ class, consistency of $T_s+U$ implies that it has two mutually inconsistent bi-interpretable extensions. If $U$ is computably enumerable, the extensions can be computably axiomatized. A final bounded matrix contributes no blocks. Earlier bounded quantifiers count. The bound is uniform over $U$.

**K2.** Tightness of $\mathrm{KP}+U$ implies inconsistency of every $T_s+U$ and hence of $\mathrm{ZFC}+U$. The consequence concerning $\mathrm{MOST}_{\mathrm{Ind}}$ uses the convention in §1. The application to bounded Zermelo theory plus KP, $V=L$ and the nonexistence of a countable transitive model of full Zermelo theory plus KP includes a proof of consistency in the metatheory.

**K3.** For each $W\models T_s$ and fixed standard $k$, among completions extending its true bounded-complexity theory $U_k(W)$ there are continuum many bi-interpretability classes of size $\aleph_0$. Equivalence is by parameter-free interpretations. The class count is external.

The proof uses internally finite sequences even in ill-founded $W$. Diagrams have integer labels and are coded by binary reals, with one fixed primitive recursive pairing. A certificate includes an ordinal ranking. The finite-depth game bound in Appendix A is a sufficient bound. No uniform determination of games of unbounded syntax in one cut is assumed.

## Scope and release

The foundational premises are classical first-order reasoning and the axioms of ZFC in the metatheory. The consistency hypothesis in K1 and the given model in K3 are explicit. The argument assumes neither a transitive set model of ZFC nor a determinacy or large cardinal axiom. [Background arguments](verification/FOUNDATIONS.md) and [source inventory](verification/SOURCES.md) specify the trust boundary.

The release destination is [elliotglazer/astra-6-3-math](https://github.com/elliotglazer/astra-6-3-math/tree/kp-power-set-v1.0.1/kp-power-set), directory `kp-power-set/`, tag `kp-power-set-v1.0.1`. Scope is the complete manuscript and its verification record. No correspondence, private reviewer transcripts, earlier alternative papers or third-party source files are included. No separate redistribution license is granted.

There is no essential software computation. The [build](scripts/build.py) and [verification script](scripts/verify.py) are described in the [release record](verification/RELEASE.md). The [findings ledger](verification/FINDINGS.md) separates earlier reviews from the checks on the tagged text.
