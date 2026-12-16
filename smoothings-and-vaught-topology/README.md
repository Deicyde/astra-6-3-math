# The manifold behind the smoothings

[Read the note](homeomorphism-types.pdf) · [TeX source](homeomorphism-types.tex) · [Original manuscript](../smoothings-and-vaught/manuscript/smoothings-and-vaught.pdf)

This AI-generated companion note proposes an informal topological argument for review. It is separate from the [v1.3.0 verification record](../smoothings-and-vaught/verification/RELEASE.md).

For the explicit cubical model of Appendix C.4 with nonempty ordered sort, the note gives a homeomorphism

$$
M_n \cong N^{10}\times\mathbb R^{n-10},\qquad N^{10}\subset\mathbb R^{10}\text{ open},\quad n\ge 11.
$$

## What is the factor $N$?

The whole gluing gives $N$. Write $N=C_{10}\cup_{W_9} Z_{10}$.

* For $C_{10}$, start with a ray of thickened two-spheres. Each block is $S^2\times D^3$ with a 3-handle attached along a sphere representing seven times the generator. Join the blocks by tubes and take the product with one shared $S^5$. Keep the interior and a marked open part of the boundary.
* For $Z_{10}$, thicken the four-dimensional complex encoding the graph and order. Use the nine-dimensional neighborhood $Z_0$ of §3.3 times one open interval.
* Glue along the common boundary $W_9\cong\Omega\times\mathbb R^6$, where $\Omega$ is the interior of a chain of three-dimensional shells connected by tubes. The marking uses just a coordinate disc in $S^5$.

The $S^5$ belongs to the lower construction. The entire manifold $N$ cannot split off $S^5$, as its seventh homology is torsion while its second homology has a free summand. The original $M_{11}$ is the product of this glued $N$ with a line.

Page 2 describes the coordinate change across the gluing region. Page 3 explains why the splitting stops at ten and how crossing with a line changes the end. Pages 4–6 give a homeomorphism criterion for two models with a fixed lower block template.

The splitting does **not** establish the smoothing count in dimension ten. In particular, the block permutations in the comparison argument do not realize all of the changes of basis used to classify smoothings in the original paper.

## Build

Run `pdflatex -halt-on-error homeomorphism-types.tex` twice from this directory with a full TeX Live installation. No external images, bibliography program or shell escape are required.
