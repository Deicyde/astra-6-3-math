# Findings and changes · 12 December 2026

These are author checks. No independent referee report or separate model review of this proof has been received. The entries distinguish gaps in earlier approaches, clarifications in drafts and attempts to find a counterexample to the assembled argument. Use the stable identifiers in the [inventory](CLAIMS.md) for dependencies and the [release record](RELEASE.md) for reproduction.

## Version keys

The first three rows identify local drafts for the history below. Only the complete release is distributed. Earlier findings remain attached to the objects on which they were made.

| Version | TeX SHA-256 | PDF SHA-256 |
| --- | --- | --- |
| D0, first assembled draft | `cd118a608ca2733889b04540b8a12af4fe0aefd84f0c7fab1616429d66790b8a` | `f6e4316dbb9cfcea932d27af7e7d0d3186428954d57dec3a3da27d49f5414158` |
| D1, cover and support revisions | `adc5eb4a3a19078799f0b12870310e6110ec61e9f6edfc12195fb1dd87b573ec` | `af504e0d54eff898a920e3d2423711efda90ecdbb3cd79f421750a304e410ddf` |
| D2, explicit names and iteration details | `8e4aae800c749586de769ae3611a693b6784cbcf795027ecc627f6fbc1f39929` | `c701fac9f189b1433ab88aee8d60a60e858aacd64faed75abd36f8c4f5569ba5` |
| R, 1.0.0 | `ca55eaff13dc62eee1fa2f8ffec38167a2683339e0aef43bd8cc1a06a6542310` | `a818e322d8573e6ea579ff2d587d0b7d2bfe48edf4f082114a12c6e3e4976d89` |

## R01 · Uniform witnesses

**Before D0, construction gap.** Assigning special operations separately for each parameter did not supply a covered set of witnesses. Indexing distinct outputs on the lower side injectively by all upper parameters would also order the upper labels by reals, which would defeat the intended failure of choice for pairs.

**Resolution.** That construction is excluded. D0 and all later versions use the paired spaces and finite descriptions of moves. The conjugacy calculation (3.1) transports a witness **together with its cover**, using all descriptions of moves. No choice of a description for each target is made. This is incorporated in G03 and C01. The check in R includes the enlargement of the support for the representative names.

## R02 · Releasing operations and retaining nondegeneracy

**D0, structural check.** A nonzero sum of upper codes could disappear under linear evaluation. Moreover, after forgetting symbols an untouched vector might conceal a term made with a retained symbol. An extension of maps on the inputs would then need justification.

**Resolution.** In (2.3) an indicator polynomial distinguishes any selected input of a finite sum. Untouched blocks are entire orthogonal pairs, and retained summands are direct, with uniqueness of all their arguments in the sense of (2.2). In the lower case the argument is a Boolean function with equality as functions. The injections at each finite stage are exactly the ones induced by the two constructions of (2.1). D1 separated basis maps from summands in the notation and illustrated how an untouched outermost index is treated. R also explains why orthogonality of a finite move fixes the whole named constant space after lifting. Rechecked A01–A04, G01–G03, N02, P01 and P05.

## R03 · Access to covers from the full extension

**D0, omitted justification.** Lemma 4.3 asked M to choose a sequence of covers belonging to N. Invoking Choice in M requires an available set of candidates. Definability of N as a class in M had not been established.

**Resolution incorporated in D1.** Transitivity of K puts every rooted transitive closure under consideration inside K. Equation (4.1) forms one set of pairs in N using the power set in N of the product of T with K. That very set is available to M. Use it for all choices, then apply sequence closure to the selected sequence. Proposition 5.1 fixes a name for the same set at its original support. D2 spelled out the recovery of a graph on a countable ordinal and the empty case. Rechecked N01–N03, C01, Z02, P06 and M01 in R.

## R04 · Common support versus invariance at a given support

**D0, possible ambiguity.** Countable closure supplies some common support for a family of table names. An arbitrary enlargement may change the frames, their orbits and the local decision lemma.

**Resolution incorporated in D1.** The graph construction in §7.1 commutes with every member of the original stabilizer below the fixed condition. It uses the transformed test bits, all completions, and uniqueness of the value. Indices stay fixed under every iteration. This proves invariance at the required support. In Proposition 5.1 enlargement is used only for the equivariance of the collected graph. The moves are still taken at the original support. Rechecked C01 and P01–P06 in R.

## R05 · Degeneracy and cyclic comparisons

**D0–R, attempted obstruction.** A pairing-preserving map on subspaces of a dual pair need not start with a perfect restricted pairing. Also three copies of a comparison could prescribe inconsistent pairings or contradictory bits at a common coordinate.

**Disposition.** Lemma 3.1 first embeds both source and target into a finite perfect pair and then extends using the kernels of two surjections onto the same coordinate space. A degenerate initial pairing causes no exception. In Lemma 6.1 each cyclic edge sets both directions of pairing on exactly one unordered pair of new lists. Entries involving the common bases are fixed by thinning. The shared columns are in the lower closure of the common span by Lemma 2.2, so their assignments agree. The same intersection check gives compatibility after the swap in Proposition 6.3. The arguments were present in D0. D1–R clarify the finite data and the transported conditions. Rechecked G01, A04, Z01–Z03.

## R06 · Simultaneous tests for the intersection lemma

**D0–R, attempted obstruction.** A successful first test need not succeed together with one predetermined second test. Two completions may have extra common directions. A statement naming the output could carry hidden parameters.

**Disposition.** The decision concerns definedness and equality without naming the output. The proof uses two copies of that decision with the same fresh second frame. The displayed intersections in Lemma 7.2 identify both their overlap and their entire restriction to the original candidate spaces. Beyond those spaces, countably many trials have disjoint additional columns. An extra fresh first frame handles excess overlap by two applications of the first case. D1 detailed the combination of the two linear functionals and the ground parameters used for the trials. D2 made the infinite sequence explicit. R expanded the decision argument of Lemma 7.1 and kept its statement together on page 9. Rechecked all of P01–P06.

## R07 · Zero coordinates, symmetric codes and joint quotients

**D0–R, attempted obstruction.** A choice of an upper basis could break symmetry. The zero lower input could remove a whole slot. Least spaces for two independently chosen covers need not be related.

**Disposition.** Lemma 8.1 records all successful bases for the least table index, ordering only lists of reals. Formula (8.1) uses a polynomial taking value one at zero. Nonzero lines over the two-element field distinguish different lower inputs. Empty lists omit their factor, with both empty giving the countable part. Theorem 8.3 starts the target family with composites from the entire closed source family at one support, which proves (8.2). D1 clarified the individual parts and uniformity of the successful test. Rechecked P02–P06 in R.

## R08 · Actual model and scope

**D0–R, logical check.** Reasoning in a generic extension could leave only a consistency statement requiring a transitive ground. A countable list of decisions alone might produce an ill-founded relation.

**Disposition.** Appendix A gives Boolean values in the ground. Satisfaction with variable formula codes refers only to a set. Lemma 9.1 decides ordinal ranks as names are admitted and schedules all witness requests. Equality respects the ranks and membership strictly decreases them. D1 specified the single coded satisfaction formula, and D2 made explicit that no lower bound of the descending conditions is needed. This yields the countable transitive set asserted by Theorem 1.1 in ZFC. The nonderivability consequence is stated relative to consistency of ZFC throughout. Rechecked F01–F03 and M01–M02.

## Closeout

The final check on R followed the last clarification to Lemma 7.1 through its uses in Lemmas 7.2 and 8.2, the joint comparison and the main theorem. All points above are resolved at the stated scope. No known required mathematical or source check is open. This is an author assessment, with the limitations in [RELEASE.md](RELEASE.md).
