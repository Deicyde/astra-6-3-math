[![The manifold behind the smoothings. Glue the thickened four-dimensional complex Z₁₀ to the lower piece C₁₀ along their shared nine-dimensional boundary W₉. Near a point of W₉ two half-spaces form a full ten-dimensional neighborhood. The union is N, and M₁₁ is N times a line.](gluing.png)](homeomorphism-types.pdf#page=1)

[![Inside the pieces. Seven parallel discs joined by six bands give the core of one 3-handle. Join the resulting blocks along a ray and take the product with one shared five-sphere. The marked strip uses a disc in that sphere. In the upper piece a vertex and an incident edge give two spheres whose wedge becomes their product after attaching a four-cell.](pieces.png)](homeomorphism-types.pdf#page=2)

[Read the note](homeomorphism-types.pdf) · [TeX source](homeomorphism-types.tex) · [Diagram source](visual-introduction.tex) · [Original manuscript](../smoothings-and-vaught/manuscript/smoothings-and-vaught.pdf)

## Results and scope

The product theorem and the explicit change of coordinates are on pages 3–4. Page 5 gives the obstruction to splitting off another line and computes first homology at infinity. Pages 6–8 compare cubical models with the same lower block template.

This AI-generated companion note proposes an informal argument for review, separate from the [v1.3.0 verification record](../smoothings-and-vaught/verification/RELEASE.md). The splitting alone gives no smoothing count in dimension ten.

## Build

Run the following commands from this directory with TeX Live and Poppler. The diagrams are drawn in TikZ. The last two commands regenerate the README previews from the PDF.

```sh
pdflatex -halt-on-error homeomorphism-types.tex
pdflatex -halt-on-error homeomorphism-types.tex
pdftoppm -png -singlefile -f 1 -r 180 -x 122 -y 160 -W 1285 -H 1660 homeomorphism-types.pdf gluing
pdftoppm -png -singlefile -f 2 -r 180 -x 122 -y 160 -W 1285 -H 1660 homeomorphism-types.pdf pieces
```
