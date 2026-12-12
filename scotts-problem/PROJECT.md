# Project brief · Scott's problem

Scope fixed for the combined v3 release in the private repository [elliotglazer/astra-6-3-math](https://github.com/elliotglazer/astra-6-3-math). This document states the targets. Proofs are in [scott.tex](paper/scott.tex) and the linked [supplement](verification/Foundations.md).

## Objects and quantifiers

The ambient theory is classical ZFC with ordinary first-order logic. Consistency results are relative to consistency of ZFC. No transitive model, inaccessible cardinal, determinacy hypothesis, or restriction on presentations is assumed. A model is a set-sized first-order structure, possibly of any infinite cardinality. Every use of a PA standard system concerns a nonstandard model. Reals are subsets of the true natural numbers in the universe in question. Arrays and relations use fixed recursive pairings. A trace records the standard positions of binary digits. A Scott set is a nonempty ideal under Turing reducibility and finite join, with a path in the ideal through each infinite binary tree it codes.

The ground-model CH assumption in T1 and for the continuum clause of T2 is explicit. The positive direction is conditional on CH. No additional unresolved mathematical assumption is used. The constructions do not purport to give a ZFC theorem that a nonrealizable Scott set exists.

## Targets

- **P**. Every Scott set of cardinality at most $\aleph_1$ is realizable.
- **T1**. Over CH obtain a ccc extension with $2^{\aleph_0}=\aleph_2$ and an $X$ of size $\aleph_2$ with $\mathbb R^{L(X)}=X$ and no realizer in the full extension. Use the transitive-base convention for $L(X)$. No choice in that class is assumed.
- **T2**. A ccc forcing of size $\aleph_2$ adds an $S$ of size $\aleph_2$ omitting $0'$ such that for every nonstandard PA model $M$, $S\subseteq\operatorname{SSy}(M)$ implies $0'\in\operatorname{SSy}(M)$. Starting from CH, the continuum is $\aleph_2$ there.
- **T10**. For any countable nonstandard PA base omitting $0'$ from its standard system, and any locally eventually transitive sequence of tournaments on an infinite set of reals $I$, construct a Scott set of size $|I|$ containing the base traces and omitting $0'$. For this set a pairwise eventual repair is equivalent both to exact realization over the base and to containment in a standard system omitting $0'$.
- **T3**. In ZFC there is a nonstandard model $M$ and a realizable Scott set $S$ containing its traces, both of size $\aleph_1$, with $|\operatorname{SSy}(M)|=\aleph_1$ and $0'\notin S$. For a specified $X\in S$ no elementary extension of $M$ codes $X$ while keeping its traces in $S$.
- **I**. P and either T1 or T2 give relative independence. The paper makes no assertion of a counterexample with both incompatible jump properties, or of failure of a principle restricted to proper arithmetically closed targets.

## Trust and delivery

The verification standard is [Protocol A, edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md). The proof uses the axioms and rules above. Standard auxiliary results are supplied within the release, including the positive theorem, the finite partition bounds and the forcing argument. Literature citations give attribution and terminology. The proof uses no machine computations as mathematical premises. The build and integrity scripts only reproduce and check release artifacts.

The deliverables are the complete [PDF](paper/scott.pdf), TeX, verification records and reproduction instructions at tag **scott-v3.0.0**. Only the named repository is a release destination. No transcripts, account data, other agents' manuscripts, third-party source copies, unrelated files or prior private drafts are included. No outside review, posting to an external archive, or change of repository visibility is part of this release.
