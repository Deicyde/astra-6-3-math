# Project scope

**Forceable $V=\mathrm{HOD}$ and the order of grounds** · v1.0.0 · 12 December 2026

The object of the review is the [complete paper](manuscript/forceable-hod.pdf) and its [standalone source](manuscript/forceable-hod.tex). The [release record](verification/RELEASE.md) fixes the version by SHA-256. The [inventory](verification/CLAIMS.md) gives the checks supporting these targets.

## Statements

**T1 · The question.** In a universe $V$ of ZFC, a ground $W$ is a transitive inner model of ZFC containing all ordinals, with $V=W[G]$ for a filter generic over $W$ on a **set** order in $W$. Include the trivial ground. Set-forceability means that some condition in a set forcing forces the assertion, equivalently some set forcing forces it at the top after restriction. The question is whether set-forceability of $V=\mathrm{HOD}$ implies the existence of a ground $W$ with $W=\mathrm{HOD}^W$. The paper proposes a negative answer relative to consistency of ZFC. In $L$ the implication holds. The corresponding *consistency* question is [Hamkins and Yao, Question 20](https://arxiv.org/html/2611.19573v1#S13).

**T2 · Theorem A.** From $\operatorname{Con}(\mathrm{ZFC})$ obtain consistency of ZFC with a real $x$ such that $V=\mathrm{HOD}_x$, and a parameter-free uniform enumeration of **all** grounds by ordinals. It has $X_0=V$, $\mathrm{HOD}^{X_i}\subseteq X_{i+1}\subsetneq X_i$ for every ordinal $i$ and $X_b=\bigcap_{i<b}X_i$ at every nonzero limit. Every $X_i$ satisfies GCH. Here $\mathrm{HOD}_a$ uses the single parameter $a$ and ordinal parameters, hereditarily. The comparison with $\mathrm{HOD}^V$ does not characterize satisfaction of $V=\mathrm{HOD}$ in a ground.

**T3 · Theorem B.** With the additional separation requirement of Appendix A, $\mathrm{HOD}^{X_i}=X_{i+1}$ for every $i$. The iteration uses intersections at all nonzero limits. This is an existence assertion with modified local tables. The unmodified tables need only yield inclusion.

**T4 · Bounds and further results.** The mantle $K^*$ is not a ground. The least $|\operatorname{tc}(\{b\})|^{X_i}$ giving $X_i=\mathrm{HOD}_b^{X_i}$ is $\kappa_i$, the $i$th infinite regular of $L$ with $\kappa_0=\omega$. The least forcing size in $X_i$ making the distinguished path $x_i$ ordinal definable, or forcing $V=\mathrm{HOD}$, is $\max(\aleph_1,\kappa_i)$. At $i=0$ the forcing adds no real and preserves all cardinals, cofinalities and GCH. For $\kappa_i>\aleph_1$ this implementation changes cofinality. Proposition 10.5 treats arbitrary universes with set-forceable $V=\mathrm{HOD}$ and **sets of ordinals** as parameters. Corollary 10.6 and Appendix C concern the constructed models only.

## Construction and limits of the claim

* Stronger conditions are smaller. Binary strings are functions into $2$, and trees are sets of nodes. A certificate is an initial segment of the next path. Supports of the preparation are bounded initial segments. A rectangle is represented by its nontrivial entries on a bounded support. At a cut $b$, put $\theta_b=\sup_{i<b}\kappa_i$ and $\kappa_b=\theta_b^+$. The latter equality uses the choice of the starting model and the height bound.
* Use $L$ without inaccessibles and the first-order class constructions of Sections 5 and 8 with the finite-fragment interpretation of §10.4. Alternatively take the first inaccessible $\Lambda$ of $L$, use only set forcings in the ambient universe, and cut the resulting models at $\Lambda$. The inaccessible is not assumed in the relative consistency target. The set forcing witnessing T1 is performed **inside the constructed universe**.
* The ambient reasoning is classical set theory. No additional conjecture, computational axiom or assumption of a transitive set model of full ZFC is intended. The [published inputs](verification/SOURCES.md) and [supplementary proofs](verification/ARGUMENTS.md) delimit the trust boundary. The two jobs of the supplemental arguments are to justify the preprint comparisons used in the paper and to detail applications of ordinary forcing. The finite recursions and transfinite constructions are mathematical definitions. There are no essential computational experiments.
* The review follows [Protocol_A, edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md). The [checker](verification/check.py) is for the release artifacts. The [findings](verification/FINDINGS.md) distinguish earlier reviews from author review of the assembled paper.

## Distribution

Publish this directory only in [elliotglazer/astra-6-3-math](https://github.com/elliotglazer/astra-6-3-math) on `main` under `forceable-hod/` with tag `forceable-hod-v1.0.0`. The release carries no attribution to a human author, license grant, change of repository visibility or separate submission. Conversations, credentials, private notes, superseded drafts and copies of other authors' publications are excluded.
