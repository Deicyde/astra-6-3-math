# Ordinal comparisons

These Lean 4.33.0-rc1 adapters use the pinned versions of the BM4 definitions and the ordinary ordinal from Goucher's project. The proof that the rank of arbitrary integer triangles has the same range as the BM4 positions uses the graph proof in ../Pivot. The equality of this range with the ordinals below the full proof ordinal uses the theorem `Z2BM4.z2_eq_bm4` from the upstream development.

## Reproduction

1. Use the [pinned finite-row project](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/tree/837d7d02f96a1955b1a72ae97658fa267fb45a3b/bms-bounds), revision `837d7d02f96a1955b1a72ae97658fa267fb45a3b`. Its Lake manifest uses the [pinned Goucher sources](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) at `fd800eccc0d345f9d23dddbe86781d92c0de86b0`.
2. Prepare the dependencies and rebuild both theorem projects as in [E03](../../COMPUTATIONS.md). The imported `Forest` theorem covers both inequalities. The external projects, Mathlib and binaries are obtained separately.
3. Run the two commands in [E04](../../COMPUTATIONS.md). Keep this directory next to Pivot. Use a fresh build directory distinct from any used with the stable Lean compiler.

The local module named BM4Reference imports the upstream source, so references to it have the same identity in both developments. The standalone Pivot build instead uses the verbatim file. The script checks axiom reports and rejects unexpected dependencies.

The `--inspect` option checks saved local object timestamps and log contents. It requires an existing build in `--build` for an inspection and performs no new compilation. It cannot certify a change to upstream object files. Rebuild into a fresh directory when changing the upstream inputs.

## Main statements

* `TriangleRank.lean` defines the free-game rank and proves monotonicity, the interval criterion, and that the intervals are filled.
* `TriangleCorrespondence.lean` proves mutual simulation of strict descendants against the original generated arrays, with a separate case for the empty matrix.
* `TriangleCalibration.lean` gives `calibration`, `row_spectrum`, `clique_sup` and `full_spectrum` in the namespace `FiniteCopy.Triangle`.
* `ExactRows.lean` checks `exact_boundary`, `exact_cliques`, `below_fragment`, `fragment_interval`, `next_witness` and `exact_three_rows` using `BMSBounds.pto_eq_next_row`. The index n is at least one. The width is the number of vertices, one more than the index of the last vertex.

The interval theorem concerns positions in the free game. The linear order on histories is distinguished from the order on endpoint matrices in the paper. No result here formally constructs a derivation in an individual comprehension fragment.
