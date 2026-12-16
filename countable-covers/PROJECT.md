# A countable union in the inner model

[Manuscript](manuscript/countable-covers.pdf) · [TeX](manuscript/countable-covers.tex) · [Inventory](verification/CLAIMS.md)

## Statements

**T1.** Work in ZF. Write $R=\mathcal P(\omega)$, and form $M=L(S,R)$ from the transitive closure of $\{S,R\}$, where $S$ is any set of ordinals. No $X\in M$ with domain $\omega$ covers $R$ by sets countable in $V$. This includes non-disjoint covers, empty sections and the internal assertion of $M$. There is no assumption that $V$ has choice, dependent choice or a countable cover.

**T2.** Suppose in $V$ there is an ordinal-indexed cover $A$ of $R$ by countable sets and no injection $\omega_1^V\to R$. For each ordinal-indexed family $\vec X\in M$ one real $p$ works simultaneously. Each section either consists entirely of $\mathrm{OD}_{A,S,p}^V$ objects or admits an injection of $R$ in $M$. For sections of reals, the injection may be continuous and all exceptional sections together are contained in a single set countable in $V$. The parameter $A$ is a single object. No entries of its transitive closure are free parameters. The conclusion about arbitrary objects concerns ambient definability.

**T3.** There is no cover as in T1 specified by one projective relation with real parameters, or even by separate finite formulas using one supplied sequence of real parameters. Under just the no-injection hypothesis of T2, no union of an ordinal-indexed family of countable sets in $M$ surjects onto $R$ in $V$.

Countability means injectability into $\omega$. A sequence of enumerations is never part of the hypotheses. In T1 the hypothesis on $S$ is important. An arbitrary additional parameter could itself name an ambient decomposition. No separation from general ordinal definability, cardinal arithmetic of a particular forcing model, or consistency of the existence of an ambient cover is claimed.

## Release scope

The destination is the public [astra-6-3-math repository](https://github.com/elliotglazer/astra-6-3-math) in the directory `countable-covers/`. The release contains a single TeX source, its PDF, the author review records, a manifest and standard-library scripts for integrity and reproduction. It includes no private correspondence, source archive or third-party text. The mathematical argument is self-contained relative to ZF and elementary logic. There is no essential computer calculation.
