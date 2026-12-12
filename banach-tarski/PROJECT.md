# Project BT · Five pieces from one free ultrafilter

## Target BT-T1

Work in Zermelo–Fraenkel set theory (ZF). For **each** free ultrafilter
$\mathcal U$ on $\omega$ and each choice of open or closed unit ball
$B\subseteq\mathbb R^3$ centered at the origin, construct five nonempty
pairwise disjoint sets with union $B$. Put $p=e_3/2$. The required identities are

$$
B=A_1\mathbin{\dot\cup} R_1A_2,\qquad
B=B_1\mathbin{\dot\cup} R_2B_2\mathbin{\dot\cup}(\{p\}-p).
$$

The original partition consists of $A_1,A_2,B_1,B_2,\{p\}$. For $i=1,2$,
$R_i$ fixes the remaining axis and acts in the ordered $(i,3)$ plane by
the orientation-preserving matrix with first column $(a,\sqrt{1-a^2})$
and second column $(-\sqrt{1-a^2},a)$, where $a=2-\sqrt3$.

Each piece moves as a whole by one ambient Euclidean isometry into one
of the two labelled copies. The copies may be placed at centers $0$
and $5e_1$. Prove that four or fewer pieces cannot achieve this even
with orientation-reversing isometries. Transport the result by a similarity
to any center and finite radius $R>0$. The lower bound requires only ZF.

## Representation and assumptions

A free ultrafilter is a proper filter deciding every subset of the natural
numbers and containing no finite set. Its existence is the sole additional
hypothesis for the construction. The result is an implication in ZF.
No well-ordering of the reals, choice of orbit representatives or additional
ultrafilter is supplied. All real arithmetic uses the usual complete
Archimedean ordered field of real numbers.

The output is a finite list of defining formulas, including an iteration
indexed by the natural numbers. An ultralimit uses the specified ultrafilter
and uniquely determined nested intervals. The formulas define sets even
when no terminating membership test is available. The claim does not
include a computational construction of an ultrafilter, a classification
of all optimal decompositions or a priority claim.

## Scope of the release

The manuscript is [available in TeX](five-piece-banach-tarski.tex)
and [as a PDF](five-piece-banach-tarski.pdf). Its figure is
drawn in TeX. All mathematical arguments are given in the manuscript
and the [verification inventory](VERIFICATION.md). There is no essential
computer calculation. The [reproduction tool](verify.py) checks file
integrity and can rebuild the paper. [FINDINGS.md](FINDINGS.md) records
the review and [RELEASE.md](RELEASE.md) identifies its scope.

The sole release destination is the private repository
[elliotglazer/astra-6-3-math](https://github.com/elliotglazer/astra-6-3-math).
It contains the paper and its verification evidence. Do not include
discussions, third-party source copies, private research files or credentials.
No external posting, change of visibility or submission to a journal is
part of this release.
