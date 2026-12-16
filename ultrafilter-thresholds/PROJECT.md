# Conservativity at finite types

[Paper](manuscript/ultrafilter-thresholds.pdf) · [TeX](manuscript/ultrafilter-thresholds.tex) · [Proof inventory](verification/CLAIMS.md)

## Conventions

Work over ZF. For each external natural number $j$, $D_j=V_{\omega+j}$ and $\mathsf U_j$ asserts that there is a proper ultrafilter on the full power set of $D_j$ containing no singleton. It need not be uniform. Reals are subsets of $\omega$. Identify the hereditarily finite sets with integers, carrying arithmetic along this bijection. All higher sorts are full power sets in the universe under consideration. A conservativity assertion is a statement about derivability of sentences with no parameters. Consistency lower bounds are relative to the consistency of ZF.

## Targets and scope

**T1 · Projective threshold.** Over ZF, prove conservativity for all sentences of second-order arithmetic at index 4 and failure at every smaller index. Exhibit by finite instructions a lightface $\Pi^1_4$ sentence $\Psi$ consistent with ZF which implies that there is no free ultrafilter on $\mathcal P^2(\mathbb R)$. Also exclude a finite-change invariant subset of $2^\omega$ reversed by complementation. The separating consequence is $\neg\Psi$. Check separately the opposite polarity at level four and the projective question over ZF + DC.

**T2 · Finite types.** For each fixed $1\le d<\omega$ and either base ZF or ZF + DC, determine the exact threshold for

$$
\forall A\subseteq D_d\ \exists B\subseteq D_d\ \varphi(A,B)
$$

where the matrix has equality, arithmetic, adjacent membership and arbitrary quantifiers of sorts $0,\ldots,d$. Finite blocks of one kind are allowed. The target value is $d+3$. At $d=1$ these outer variables already range over sets of reals.

**T3 · Constructions.** In the upper bounds preserve a specified failure, using an amorphous subset at the target index over ZF, or a free countably complete ultrafilter concentrated on a subset with no linear ordering over ZF + DC. In the lower bounds establish the transfers inside ZF, using the particular forcing models only to prove consistency. All model arguments are interpretations for individual sentences and finite proofs. No assumption of the existence of a transitive set model, large cardinals or choice in the ambient universe is made.

**T4 · Unrestricted finite types.** In the language $\mathcal L_d$ with arbitrary quantifiers through $D_d$ and no predicate variables of higher sort, determine the least index over ZF for every fixed $d\ge1$. The target value is $d+3$. For $d=1$ this is T1. For $d\ge2$ give finite instructions for an $\mathcal L_d$ sentence $\Xi_d$ which excludes $\mathsf U_{d+2}$ over ZF and is consistent relative to ZF. The assertion sought over ZF + DC at $d\ge2$ is the interval $[d+2,d+3]$ only. No assertion is made about the number of alternations needed for $\Xi_d$.

## Release

The public destination is [astra-6-3-math](https://github.com/elliotglazer/astra-6-3-math), directory `ultrafilter-thresholds/`. The release contains the complete manuscript, verification records, integrity manifest and reproduction scripts. It includes no correspondence, private drafts or copies of third-party sources. The finite definitions of the separating sentences are mathematical constructions. No mathematical assertion rests on running a computer program.
