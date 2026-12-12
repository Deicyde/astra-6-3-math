# S01 · What the hybrid step assumes

**PG158 assumes (7.5).** This is a scope decision. We leave unresolved whether the published proof of the general large sieve theorem establishes all the uniformity required to drop the condition. The checks below do not establish that the theorem is false.

## Statement checked

M. P. Young, [The large sieve for self-dual Eisenstein series of varying levels](https://doi.org/10.4064/aa230213-1-1), Acta Arithmetica 214 (2024), 39–88. The author compared the rendered journal pp. 40–41, (1.3), Theorem 1.1 and (1.6) with [arXiv v2, p. 2](https://arxiv.org/pdf/2208.03358v2#page=2). The published formula has a bar over the character in the denominator. Plain-text extraction can lose it. The diagonal on multiplication of the two ratios also requires it. A character of order four mod 5 already separates conjugation from multiplication on a nonreal value.

[H, Lemma 7.2](../manuscript/chapters/hybrid.tex) uses the **statement**. It retains all characters of the fixed modulus and primitive characters of coprime varying modulus, including the modulus-one convention. Use product height on positive coprime pairs. A block of products has upper endpoint $N\le L$. Translate $s=t+3T$ and replace the coefficient by $b_{u/v}(u/v)^{-3iT}$. The phase cancels and the squared norm stays unchanged. The interval maps exactly to $[2T,4T]$ for time parameter $4T$. After division by $T$ the principal terms are $4Q^2k_0+N/T$. The additional logarithmic block count and a sufficiently small fixed power of the input parameters fit inside $x^\varepsilon$. The proof in H also removes nonunit obstructions before reducing products of fractions.

The trace in H consumes (7.5), then T uses the fourth moment for S74–S81. No later step imports any of the auxiliary formulas examined below. The [opening theorem](../manuscript/opening.tex) and [final deduction](../manuscript/conclusion.tex) both retain (7.5).

## Questions about the proof of the source theorem

These are author checks against rendered printed pages, following objections to the earlier manuscript. The proposed local changes describe what would need verification. They are neither published corrections nor a proof that the recursions still close.

**Y1 · pp. 50–52, Lemmas 2.1 and 2.2.** Take $Q=N=T=1$ and let $k$ contain every prime through $2P$. For large $P$, the original norm is positive at the pair $(1,1)$ and $q=1$. For any prime $p$ in $[P,2P]$, products or varying moduli in $(p/2,p]$ all have a factor in $k$. Enlarging either range this way can make the new norm zero. The selection of an auxiliary prime must take account of $k$. One would need enough available primes after excluding divisors of $k$ and controlling the mass lost at the selected prime.

**Y2 · pp. 55–56, Lemma 4.2 and Corollary 4.4.** Length-$U$ intervals with indices differing by two can contain pairs with difference in $[U,2U]$ on a set of positive measure. For example take positions $.75U$ and $2.25U$ relative to a common origin. Include those offsets and translate consistently from the $T/2$ origin, also in the reverse decomposition of the polar term.

**Y3 · pp. 57–58, Lemma 4.5 and (4.13).** In an average over lifts, nonunits contribute zero but count toward the printed denominator. For the principal character mod 3 the detector gives $1-2/3=1/3$, whereas primitivity requires zero. Instead average on the kernel of the surjective map of unit groups modulo $q$ to those modulo $q/d$. Its size is $\varphi(q)/\varphi(q/d)$. Orthogonality tests descent to the smaller modulus, and divisor inversion then tests primitivity.

**Y4 · pp. 64–68, (4.40) and the split before (4.43).** For a prime occurring in both moduli with unequal exponents, the quotient of primitive local characters has the larger conductor exponent. Multiplying the two displayed factors that include both smaller powers counts an extra $q_1^-q_2^-$. For example 9 and 15 give conductor 45, while their product is 135. A possible split uses $q_i' q_i^+\sqrt{r'k'}$ in the conductor alone. The smaller powers must still be tracked in the character families.

**Y5 · p. 71, Lemma 5.1, (5.1)–(5.2).** Write $z=p^{-s}$. At $p\mid c$ the local series is $(1-z)^{-1}$ regardless of divisibility of $d$. At $p\mid d$, $p\nmid c$, it is 1. Otherwise it is $1+(1-1/p)^{-1}z/(1-z)$. Thus the adjustment for $d$ should omit primes already in $c$. The reciprocal inside the last series also matters. For $c=1,d=2,s=2$ removing the unrestricted factor at 2 requires $3/5$, while the printed expression gives $6/7$.

The five groups above were raised in automated GPT-6.3 Astra review of D10. The project’s author-side checks examined printed page images. The source-status objection is resolved here by limiting the claim. A search by title, DOI and arXiv identifier through the release date found no later indexed correction, retraction or substantive public challenge to the theorem in the [journal listing](https://www.impan.pl/get/doi/10.4064/aa230213-1-1), [author’s publication list](https://sites.math.rutgers.edu/~mpy4/research.html), [arXiv version history](https://arxiv.org/abs/2208.03358) or related search results. The preprint v2 already records corrections during refereeing. The search cannot establish absence of unindexed objections or resolve a proof question.

## Uniformity still to check

**Y6 · pp. 73–74.** Grouping the fixed characters by conductor $h\mid k$ is legitimate with the common nonunit mask. A size hypothesis at $Q^2 kT$ does not automatically hold at $Q^2 hT$. For $Q=T=1,N=k,h=1$ the ratio of the latter to $N$ is $1/k$. Any enlargement argument must work uniformly for each such $h$.

**Y7 · pp. 57, 68, 74, 84–85.** At $Q^2 kT=N$ the literal choices in (4.48) and (5.37) give ratios of cutoff to upper scale equal to $(QkTN)^\epsilon$, above the earlier $1/100$ restrictions. The two losses from (5.31) and (5.32) must also be counted together. In (5.39) the last lower endpoint needs checking at equality. With all divisor parameters one and integral $Y$, the term $q'=Y$ can be counted twice. A disjoint partition needs a strict endpoint on one side.

A resolution for an unconditional claim would have to verify the affected transforms, cancellation, range changes and error terms through the iteration, or supply another adequate theorem. This [release](RELEASE.md) does not use any such proposed repair.
