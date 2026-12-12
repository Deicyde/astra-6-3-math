# Three notions of evenness in ZF

Version 1.0.0 · 12 December 2026

## Scope

All sets in the target theories are pure sets. Work in classical first-order ZF with Power Set, Replacement and Foundation. Infinite means not bijective with a natural number. Let $2=\{0,1\}$. Write $X\sim Y$ for the existence of a bijection.

* **WE** asserts that every infinite $X$ has a partition into two-element sets, with no choice of representatives required.
* **ME** asserts that for every infinite $X$ there exists a set $Y$ with $X\sim 2\times Y$.
* **SE** asserts that $X\sim 2\times X$ for every infinite $X$.

**T1.** Derive the consistency of ZF + DC + WE + ¬ME from the consistency of ZF. Here DC concerns a binary serial relation on a nonempty set and a sequence of length $\omega$.

**T2.** From the same consistency hypothesis derive the consistency of ZF + ME + ¬SE. No dependent choice hypothesis is part of this target. The quantifier in ME ranges over the entire resulting universe.

**T3.** Verify the two forward implications in ZF and deduce strictness from T1 and T2. The two countermodels may differ. These are relative consistency statements, without any hypothesis about the existence of a transitive set model.

**T4.** As an additional conclusion, verify Corollary 19.3 in the second interpretation. The reals are well-orderable there. The witness $X$ against SE has a partition into $2^n$ indexed equipotent parts with specified bijections for every individual $n<\omega$. There is no sequence of these data for all $n$, so countable choice fails.

## Representations and checks

The first construction uses finite binary changes in $\omega_1$ rows, countable label sets and finite projections of permutation groups. The second uses towers of every positive finite height, triangular groups over the two-element field, and a distinct auxiliary affine group over a field of size $\omega_1$. Its forcing uses countable conditions. The tower argument concerns arbitrary actions, including actions in the intermediate forcing interpretations. The proof must justify that application and the decoding of all the matchings as symmetric names. An argument confined to a model with atoms or bounded ranks does not meet T2.

The foundations and elementary auxiliary results are included in the manuscript. The only starting assumption for the consistency implications is the consistency of ZF. No empirical computations or formal verification axioms enter the conclusions. The [algebra script](scripts/identities.py) checks selected identities exactly. The [release script](scripts/verify.py) checks file hashes, invokes that script and can rebuild the paper. See the [claim inventory](verification/CLAIMS.md), [source checks](verification/SOURCES.md), [findings](verification/FINDINGS.md) and [release record](verification/RELEASE.md). This file defines scope, without certifying the claims.

## Delivery

Publish the complete [TeX](manuscript/evenness.tex) and [PDF](manuscript/evenness.pdf) with the verification record and build instructions in the `evenness/` directory of [elliotglazer/astra-6-3-math](https://github.com/elliotglazer/astra-6-3-math), under tag `evenness-v1.0.0`. Apply [Protocol A, framework edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md). Exclude private drafts, conversations, unrelated files and copies of third-party publications. No separate submission, authorship attribution or license grant is part of this release.
