# Findings and revision history

[Project](../PROJECT.md) · [Claims](CLAIMS.md) · [Sources](SOURCES.md) · [Release](RELEASE.md)

**Record R1.** 12 December 2026. This ledger records the starting limitations, discarded arguments, substantive concerns and repairs for the two targets. The dispositions are the author's. No independent review of the combined proof has been performed or is represented by these entries. The mathematical resolutions are in the release. Hashes of earlier work identify the scope of an earlier observation without distributing private working materials.

## Evidence versions

All digests in this ledger are SHA-256. A working version may be an incomplete TeX source. The last row identifies the manuscript checked by V1.

| ID | Material | Digest |
| --- | --- | --- |
| H0 | Earlier notes, archive of 6 December 2026 | `2c303869f4348c8dad802a05a44a892a7e7859876769d7b0d258f2e1d803b33c` |
| W0 | Standalone first separation | `7facc68a4c4d5a74dd83f3fce98925bea900fa14c6b9f1f297ee67894cd1b6d1` |
| B0 | Rotation obstruction | `7398f1dbbcd2c95390c2d853e1f095c6c66722443a5339f3524a2bf14b8f4be1` |
| B1 | Finite wreath actions and their limitation | `6fc25488f3f117f1b523716e4b121d3b731c1867f8c4e3df0ad7c1f8dc0d0a61` |
| B2 | Insertion for upper triangular actions | `536cfdd0e8245f00318b0d068ac1b545c7d195f18f6a4513dfd3e798cd5eab06` |
| G0 | Initial path substitution proposal | `c10c00b146f168377527f70cac7e339237b00b01a8fe6153a9692a0a8d852f72` |
| G0a | Matrix and module proposal | `3c037ceba0dd22657fcc1d260ce7134820e2bf4e53951a8ad930b7b8b4da83a3` |
| Z0 | Matrix tower paper with atoms | `7137d07fa2ac216f8ea800fee604b73598537debdb66d33169e4ef8ccac59fae` |
| Q0 | Regular shifts attempt | `aac02408432869ebfd568f9ea0b5d21ed2d5d616b938696a9867791d2c9dffdd` |
| Q1 | Permuted shifts attempt | `d3c2286182181dd5b1d50502b94e734ab7703c817a7754e47de24e9350892b7a` |
| Q2 | Affine construction sketch including revisions | `6d1fd6c09d6a33d0335cff2f975e922c8e4440da61ed38666abed3c607c52c4f` |
| Q3 | Joint draft before high-entry repair | `f56121a0a76ec5bfd21610047bc037f63d139bc64ec1b09563a493802e4abfbd` |
| Q4 | Joint draft after high-entry repair, before countable-subset repair | `78c8c52e699b83fc303416f46588c35ee897c7c31f9e78f4f75eef4e7053b368` |
| M1 | Assembled argument after both repairs | `2b27e2c8d982fdad42db9415bcd61d11a11e6cf20b0a5fbe132e5e065e7789ab` |
| M2 | Exact count by divisibility and countable-choice corollary | `4fded6454ec4553ed3ffe123c4435c789c144a2cbd59e8929d3f68619e9b6841` |
| M3 | Expanded return and normalization arguments | `7ba597eed4b0028be0196fb4f9745f0d69e33c8357d2685d6fea24b513ddd374` |
| M4 | First layout review and bounded-code clarification | `56e26192e1822768ae1f74ee868095f6d418181e44371f724cbccfe518732bd5` |
| M5 | Added the single-filter test and made naming and coding conventions explicit | `7b8b9ccef26909624ce728516d79718c216c7be9a9b894124db0f872a8b3fa2e` |
| M6 | Corrected the direction of antichain preservation | `a87076d1153cee9e5de2de63afd094cce7b27759dd0c4158affb6adf3bcc3e1d` |
| M7 | Explicit row calculation in Lemma 15.4 | `b5c565b68b9e9e63aa819f7b30ba29b63143084c9fc810de9b66cadc6664e931` |
| M8 | Release version 1.0.0, including the direct count of switch representatives | `a323a877061442a4ee47bd053416ad93017ac472f3d7bc19841b54337ee4588a` |

## D1

**Can the first separation be obtained by assigning odd-order labels alone?** H0 records a limitation and counterexamples to simpler Cohen systems. In particular a general quotient of a countable list need not be given by a continuous finite odd-order cocycle. The existence of a bounded witness or a pairing for all subsets of one seed does not establish WE.

**Disposition.** The parity obstruction and countable row supports are incorporated. W0 replaced the unsolved reduction by an iteration on arbitrary countable Boolean presentations. In §§3–6 a minimal bound divides the rows into the range where a canonical finite transversal would be forbidden and the range where the projected return group supplies a Sylow subgroup. W4–W6 check that the change on earlier rows can be followed by a higher-row correction without changing the required parity. M3–M6 clarify the tests on entire finite lists, conjugation and code laws, including that the Sylow projections used are finite coordinate projections. In M8 rechecked W1–W9, including infinite tag lists, empty ranges, the limit and the common support for all decoded graphs. There is no conclusion here about the unrestricted assertion in the particular odd-order construction of H0.

## D2

**Do finite tests suffice for simultaneous group actions?** B0–B2 gave obstructions to extending rotation, finite wreath and coordinate insertion calculations to all quotients. Finite parity tests miss stabilizers relating arbitrarily many factors. G0 also left open how to commute the inserted elements with the old group in the presence of incident edges.

**Disposition.** Those constructions are excluded as proofs of T2. The matrix method in G0a and Z0 is incorporated with the checks G2–G9. In particular a commuting action on one retained orbit leads to a homomorphism to a section of the entire group. Lemma 9.2 treats an arbitrary such map. The single lifted switch has finite support even if the targets have no common depth. Its support is fixed before either path length is chosen. Proposition 10.3 processes rows in predecessor order so every old incoming contribution already acts trivially. In M8 rechecked the finite graded bounds, the placement of the abelian kernel and the uses on new actions in P15–P16. No assertion about a general infinite product follows merely from checking its finite factors.

## D3

**Which part of the argument with atoms survives in pure sets?** Z0 used actual permutations of atoms in its positive assertion. A bounded transfer of the counterexample controls too few sets. Q0 attempted to synchronize large return families by discarding bad shifts, but the excluded sets could contain all earlier shifts. Q1 still had permutations acting on the data in supposedly frozen rows. A bound on the number of labels or a fixed-filter action was missing.

**Disposition.** Retain the group theorem, and construct separate pure symmetric names. Q2 introduced polynomial evaluations, permitting a finite set of vanishing constraints and a countable-dimensional coefficient space. The proof uses (K1), (K2) and the actual-key calculation in Lemma 14.2. It does not require that the action on a key factor through finitely many evaluations. Lemma 14.4 proves entrywise invariance. The comparison in §15 of M5–M8 identifies exactly where an ordinary action follows. Lemma 18.1 bounds indices within a cell using the normal subgroup of the restricted profile. Rechecked P1–P7 and P12–P20, including the verification of both key requirements after adding new coordinates. The abandoned shift arguments are unnecessary.

## D4

**Could the algebra lose uniformity or change sign?** The depth induction in G0a and Z0 and the left function action require more than separate finite witnesses. Potential problems included the varying outer vectors in the power-of-two cancellation, the direction of translation of coefficients and the use of a diagonal containing the corner.

**Disposition.** In Lemma 9.1 the cancellation occurs between fixed outer terms. The number of trial changes is bounded by the thinned root before choosing $M$. The triple selection allows the prescribed source contractions while the other colors between petals remain zero. In §11 the column of $g\mapsto f(g^{-1}v)$ is acted on from the left. For $t\in T$ we have $(d^{-1}t)(1)=t(d)$. The diagonal action on $p$ replaces the argument by $c^{-1}b$ in both factors. The allowed coefficients on the central-corner factor kill precisely the ambiguity by the corner together with the identity when testing for membership. Checked G3–G5 and G7–G10 again in M8. The resulting finite multiplicity is used in P6 and P20.

## D5

**The original high-entry assertion was too strong.** Q2 and Q3 attempted to infer equality with $Z_*\tau$ on all of $q\mathbin{|}M$. The four translates by $g^uT^v$ give comparisons involving $T\tau$ and $Z_*T\tau$. Pulling back by $T$ can change the arbitrary refinement on which the comparison must be established. This is a gap in that inference.

**Repair.** Q4 uses only the overlap of the projected plan and its $Z_*$-translate, which is what (7) requires. Given a common extension of the two end plans, join it with the eight translates $Z_*^w g^uT^v q$. Comparison with the extension uses the two end restrictions. In pairwise comparisons the coefficient contains $w'-w$ as well as $(u'-u)v'$. Compare on $gq,gTq$ and $Z_*q,Z_*Tq$ on the resulting common refinement. This gives the desired equality there without moving that refinement. M7 explicitly writes the dual row calculation, which needs no transpose closure of the profile algebra. Rechecked Lemma 15.4 and its use in Proposition 15.5, the product argument in Lemma 16.2 and the downstream P10–P20 in M8. The supplementary check C1 agrees with both formulas. No unconditional high-entry comparison is used.

## D6

**A sequence of translates need not represent the intended orbit at the same filter.** Q2 and Q4 treated an infinite orbit of a full family by translating a single original constituent name. The selected constituent may agree with the section only locally. Translating the constituent also translates that event.

**Repair.** In M1, with the further clarifications in M5–M8, compare the section and the constituent on their agreement event in the final forcing. The smaller common affine support fixes the comparison. Lemma 14.4 gives invariance under row changes away from the new finite zero set. The supported row subgroup at a possibly larger level therefore fixes that point as a class. Exclude the countably many additional rows of the chosen transports and decode the **sections** by all agreeing candidates on an invariant event. In the finite-orbit case use the derived subgroup inclusion and countably many finite exception sets. In the nonfull case Lemma 17.1 provides simultaneous availability and distinctness on one extension using a fixed finite set of slots. Rechecked Lemma 19.1, the extension of the partial pairing in Theorem 19.2 and the choice distinction in Corollary 19.3, P18–P20. No countable completeness of the second support filter is assumed.

## D7

**The direction of antichain preservation was misstated.** Appendix A.2 through M5 attributed preservation of incompatibility to the projection to a prefix. Two conditions with different bits at a later key may have exactly the same prefix. This assertion about the projection is false.

**Repair.** Starting with M6 the statement is about the inclusion of the earlier forcing. Project a common extension to prove preservation of incompatibility. Lift a strengthening of a prefix to prove preservation of maximal antichains. For a finite-support limit every condition occurs at some stage. The actual prefix constructions in §§5–6 and 13 already supply the lifting. Rechecked F2, W6–W9 and P3, P5, P17–P19 in M8, including uses on arbitrary Boolean joins and on the persistence of earlier diagrams.

## D8

**Must separate choices of halvings be available together?** M2 added the countable-choice corollary and a divisibility calculation. Applying the universal statement successively a fixed finite number of times does not by itself supply a choice sequence.

**Disposition.** M8 includes a direct check of the exact count as well. In §11.4 all switch representatives have the specified terminal stabilizer. The quotient by strict primary matrices distinguishes their double cosets. This gives $2^h$ independently of the iterative parity lower bound. A proposed common supported sequence would force divisibility of this same count by $2^{h+1}$. Rechecked G10, P6 and P20 against Theorem 19.2 and Corollary 19.3. Countable closure is used in the full interpretation for ground data, never as a general countable choice rule for the second symmetric model.

## D9

**Do individual comparisons prove gluing for a product?** Q2 identified the need to control conflicts on intermediate conditions. An endpoint overlap need not itself extend an intermediate plan.

**Disposition.** M1–M8 use separate auxiliary slots for every copied generator and one complete list on each interior step. In a comparison, deleting unshared terms requires $-B_{\rm shared}A_{\rm private}$ in addition to the private terms. Pulling back a private unit column and splitting the actual key space puts these entries in its high algebra. This validates the deletion on both keys and symbols. Rechecked P11–P14 and P15–P19 in M8. C1 deliberately omits this term once and detects the failure. This negative control is a test of the checker, separate from the proof.

## Closure

The final author check covers the assembled M8 argument and its announced conclusions A0–A5. The earlier gaps D5–D7 are recorded against the versions that contained them. No unresolved required mathematical or source check is known to the author. The separate limits on independent and formal review remain as stated in [the release record](RELEASE.md).
