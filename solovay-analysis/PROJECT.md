# Solovay analysis and the projective consequences of ZF

[Article](manuscript/solovay-analysis.pdf) · [TeX](manuscript/solovay-analysis.tex) · [Proof inventory](verification/CLAIMS.md)

## The question and the theorem

**T1.** For every standard sentence $\varphi$ of two-sorted second-order arithmetic, does $\mathrm{ZF}\vdash\varphi^*$ imply $\mathrm{SA}\vdash\varphi$? The star interprets the number and real sorts by $\omega$ and the full $\mathcal P(\omega)$ in the set-theoretic universe in which it is evaluated.

**T2.** Exhibit a single parameter-free $\Sigma^1_4$ sentence $\Phi$ such that
$$
\mathrm{ZF}\vdash\Phi^*,\qquad
\operatorname{Con}(\mathrm{ZFC})\ \Longrightarrow\
\operatorname{Con}(\mathrm{SA}+\neg\Phi).
$$
This refutes the implication in T1 assuming $\operatorname{Con}(\mathrm{ZF})$, by passage to $L$. The consistency qualification concerns the separation. The positive provability assertion in T2 is unconditional. No claim of minimal projective complexity is part of T2.

## Languages and bounds

SA is $Z_2$ with the schemes of projective dependent choice, Lebesgue measurability, the Baire property and the perfect set property. Formulas may use arbitrary real and integer parameters. Comprehension and induction are full. A dependent sequence is one real coding all its sections, starting at a given point. Regularity witnesses are coded in the real sort. In particular countability may be witnessed by an enumeration (with the empty case allowed), and the perfect tree alternative concerns all branches present in the structure. The metatheory for the model construction is ZFC. A model of SA here is a first-order two-sorted structure. Its integers can be nonstandard and its second sort need not be externally full. No countable transitive model assumption is made.

Use well-orders on subsets of the integers, including the empty order, with countable tuples of bits coded by a fixed recursive pairing. The generator for $\Phi$ is (1.1)–(1.2) with Lemma 1.2. It has two guards, inaccessibility to reals and the absence of a countable $L_\xi$ satisfying ZFC. When both hold, **one** countable ordinal $a$ must serve for every real $y$ and every countable ordinal $t$. A witness is a countable $\lambda>t$ with constructible cofinality at most $a$, a largest infinite cardinal in $L_\lambda$ and the hereditary height test of §1 at $y$. This finite description specifies the sentence without expanding it into primitive symbols. The ledger specifies the coding choices and why arithmetic checks suffice.

## Scope and materials

* The [inventory](verification/CLAIMS.md) links the proof to [background arguments](verification/FOUNDATIONS.md), [source applications](verification/SOURCES.md) and the [findings ledger](verification/FINDINGS.md). The only substantive external set-theoretic input left to cite is the pair of results on the sharp and covering identified in S01. The presentations, comparison theorem and chain are proved here.
* Formalization in a proof assistant and independent peer review are outside the release. There is no essential computer calculation. [Reproduction and review limits](verification/RELEASE.md) cover the scripts and their outputs.
* The public destination is [elliotglazer/astra-6-3-math](https://github.com/elliotglazer/astra-6-3-math), directory `solovay-analysis/`. The release comprises the single-source paper, its TeX-built PDF, versioned evidence, build and integrity scripts, and a manifest. Correspondence, research transcripts, preliminary files and third-party texts are excluded.
