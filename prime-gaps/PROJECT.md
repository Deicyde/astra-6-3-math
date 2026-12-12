# Scope of the proposed bound

**PG158 · v1.0.0** under [Protocol A, edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md). The [manuscript](manuscript/prime-gaps.pdf), [TeX source](manuscript/main.tex) and [inventory](verification/CLAIMS.md) form one argument.

## Claim and condition

Write $p_m$ for the $m$th prime. For every real $B$ there should be an $m\\ge1$ with $p_m>B$ and $p_{m+1}-p_m\\le158$. The claim in this release assumes **(7.5)** in [the hybrid chapter](manuscript/chapters/hybrid.tex). The unconditional question stays open here.

For each $A\\ge1$ and $\\varepsilon>0$ the constant may depend only on $A,\\varepsilon$. Take $x\\ge2$, an integer $1\\le k_0\\le x^A$ and real $1\\le V,T,L\\le x^A$. For arbitrary complex coefficients on positive coprime pairs with $uv\\le L$, form the sum of $b_{u/v}(\\xi\\theta)(u)\\overline{(\\xi\\theta)(v)}(u/v)^{it}$. Integrate its absolute square on $[-T,T]$ with measure $dt/T$. Sum over $V/2<r\\le V$ coprime to $k_0$, primitive $\\xi$ mod $r$ and all $\\theta$ mod $k_0$. The required upper bound is a constant times

$$
x^\\varepsilon (k_0 V^2+L/T)\\sum_{u/v}|b_{u/v}|^2.
$$

Characters vanish on nonunits. There is no restriction to primitive characters at the fixed modulus. [S01](verification/YOUNG.md) checks the implication from the published statement. This release does not rely on a proposed repair of the published proof.

## Objects, ranges and order of limits

- The [opening](manuscript/opening.tex) fixes 35 distinct shifts and their missing residues. Average over a single admissible class modulo the wheel in $(x,2x)$ with the smooth weight there. The scale is $x/(W B_0^{35})$ with $B_0=\\varphi(W)\\log(x)/W$. The signed excess is nonpositive pointwise with zero or one prime.
- [The trial](manuscript/specification.tex) uses real arrays on squarefree tuples prime to the wheel. The fragment cap is .148250. Set $Y=.286600$, $h=Y/3477$ and $X'=3189h$. Exact terminating decimals specify the input. Take left-closed shells and include the right endpoint only in the last shell. Apply the full-tuple test before erasure. Keep the ordinary multiplier on unrestricted inputs.
- The P row reaches .525858. The 81 S rows reach .532481 and five C rows reach .541220 on their designated factorizations. O is a separate positive estimate on [.573204,.573210]. These ranges make no assertion about all moduli at those exponents.
- The [appendix](manuscript/chapters/data.tex) encodes the signed coefficients, mixture, piecewise linear profiles and prefix shares. The [price chapter](manuscript/chapters/prices.tex) fixes the integer roundings. Use the same profiles and one common choice of smooth approximations. Choose the power losses small enough for every strict margin, then let $x$ grow. [The conclusion](manuscript/conclusion.tex) spends 100 millionths on approximation.

## Reproduce from this directory

Use Linux x86-64 and a writable scratch directory with at least 2 GiB free. The paper check uses a populated Tectonic resource cache. On a new machine first populate the cache with `(cd manuscript && tectonic --untrusted --outdir "$TMPDIR" main.tex)` after setting the absolute scratch path. The commands below leave their intermediates in scratch. Use separate fresh scratch for another run.

```bash
export TMPDIR="$(mktemp -d)"
export OMP_NUM_THREADS=2 PYTHONOPTIMIZE=0 PYTHONDONTWRITEBYTECODE=1
sha256sum -c --quiet SHA256SUMS
bash scripts/paper.sh
bash scripts/replay.sh
sha256sum -c --quiet SHA256SUMS
```

The [computation records](verification/COMPUTATIONS.md) identify the tools, numerical assumptions and consumer of each output. A new PDF may contain a different build identifier. Compare page text and decoded mathematics, and verify the distributed bytes separately.

## Publication boundary

The versioned destination is the `prime-gaps/` directory of [astra-6-3-math](https://github.com/elliotglazer/astra-6-3-math). [Release R01](verification/RELEASE.md) covers just this directory. Only the manuscript, its supporting code and inputs, and the verification record are distributed. Consult the linked publications for the source texts. Computational reproduction and the author’s mathematical checks have different scopes. This edition makes no claim of approval under a separate review protocol.
