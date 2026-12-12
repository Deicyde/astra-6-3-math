# Findings and draft history

[Claims](CLAIMS.md) · [Source applications](SOURCES.md) · [Background](FOUNDATIONS.md) · [Release record](RELEASE.md)

## Evidence and scope

Entries distinguish research limitations, source checks, mathematical objections and editorial issues. They summarize the construction notes, comparison of the two complete drafts and the release audit. They are author assessments. No report of an independent audit of the assembled manuscript is claimed. A hash of an earlier object identifies the version to which a concern applied. It does not transfer a verdict to the new text.

| ID | Earlier object | SHA-256 |
| --- | --- | --- |
| N1 | `club-forcing.md` | `0ff024b89bf749678ecd2454f30a3284e29841eee7a9f5b14d339ac25be96052` |
| N2 | `diagonal-clubs.md` | `8592b99c7d4bcfa9de5623bececeee8dc8e37e9f936b0d2372759608c4006ff9` |
| N3 | `localization.md` | `41a978089e175011754593f2eca0ad9b0396d64890bb88dd387f06436a88fcd8` |
| N4 | `presentation-refinements.md` | `afc3623187c6924c994f74735d27d8a48f670137efd61a8f46819117ad849bb4` |
| N5 | `products.md` | `9a7f2b7f498680dedc834cf70d20df803dd5b6685890a9c23af1619c5c27863b` |
| N6 | `sampled-strategies.md` | `f60549800607825340eac9b8270ed8577c3663e83dc392a8afa6f20d6d46734f` |
| N7 | `simultaneous-coding.md` | `ad9417b56119e2626e81f0a7397f93c431821137f209ba560581404906285dcf` |
| N8 | `singular-rows.md` | `b3b3b15e6ece7ed900f63213f8734aacbc34e7d4760ffe2e31a587e6453b059c` |
| N9 | `window-framework.md` | `9f8b8ec301557c36235e53b2b9edd31697969f6d36d6dbc58e64cd7b9917f8d2` |
| D1p | `solovay-analysis-draft.pdf` | `d88b412c39c07e2122572eb6510164ecbe5aa17daa7bdf34656ea570f8990a0b` |
| D1 | `solovay-analysis-draft.tex` | `8b483b37548fd136d4bfb35796e869580bf4b61b73c5a5bb71ada5e1167535ed` |
| D2p | `solovay-analysis.pdf` | `29e8676c87ba2d6b79b722bfc354e6821083dd2e6e443797420b14e2ead09775` |
| D2 | `solovay-analysis.tex` | `a855246385efdd0efcd5d82b927c955c7a697a81610b787e8cd6bcc0f33ee1eb` |

N1–N9 are preparatory notes. D1 and D2 are successive complete TeX drafts, D1p and D2p their PDFs. They are identified here for provenance. The complete public argument is in the [article](../manuscript/solovay-analysis.pdf) and the linked verification files. The tagged manuscript is identified by [SHA256SUMS](../SHA256SUMS).

## Source and mathematical findings

**R01 · Covering in the correct universe.** D1 and D2 used a pointer to a coding preprint for Proposition 1.3. Neither covering an unpadded countable sequence nor applying a choice theorem directly in an arbitrary ZF universe would justify the bound. The padding and internal HOD calculation were already in D2. Replaced the source with Jech and checked the standing hypothesis for the sharp, the size convention for covering, and the second use in the preliminary extension. See S01 and A03, A11, A30. The theorem and consistency assumptions are unchanged.

**R02 · Coherence and local computation of the singular indices.** N2, N7, N8 and D1–D2 used global square. The cited preprint and published article have different pagination. A reference to a global sequence alone would also leave its availability at the decoding heights to be checked. This was a source and localization issue, with no claim that global square fails. In the release, Lemma 4.2 gives a direct substitute in the special ground. If every partial least-witness function had bounded values on each bounded level, Collection would complete ZFC there. At a singular level record the actual restricted domain as well as the matrix and level. Agreement below the first failing depth on a club supplies cofinally many of the same witnesses, and equality of the resulting indices would give identical ranges at two different heights. Checked the countable-cofinality alternative, the last member of the disjoint-tail induction, the table size, marker allocation and the two applications of decoding. See A09–A12, A15–A17. The last singular index can itself be read by set satisfaction.

**R03 · Countable grounds and the forcing theorem.** A transitive-model assumption would strengthen the premise of D1–D2. D2 added a quotient treatment and explicit preservation checks. It still cited an author manuscript for the atomic recursion. The accessible witnessed-forcing theorem discussed in S02 is stated with a transitive ground. The released §2.1 proves the recursive clauses in the ground. In particular a predense witness chosen before the final strengthening need not be an extension of it. The supporting sets are allowed to meet the cone by compatibility. Membership uses one chosen pair, inclusion uses simultaneous reductions and equality has two separate lists. Induction on the two name ranks and the tie order verifies the clauses. F03 supplies equality and evaluation details. Rechecked Separation and Collection with predicates, Power Set separately, all name projections, and the two uses of uniformity. See A05, A07, A13, A18–A23, A26–A30.

**R04 · Separate witnesses need not form a model.** N6 records a different partial strategy with an unresolved dependence on an input tuple and the choice of largeness notion. N1, N3, N7 and N8 stop at local reductions or individual coding constructions. N5 identifies the missing comparison for regularity. Those limited outcomes stand as recorded. The proof in D2 and the release takes another route. Proposition 2.1 explains why a union using only reals from ordinary set extensions over the ground would still have a uniform bound. The release uses all the columns over one ground, the comparison in §13 and the scheduled chain in §16. No simultaneous witness assertion is inferred from the early local work. See A04, A13–A30.

**R05 · The height test and rank of the sentence.** D1–D2 and N3. A cofinal map need not be inside the proposed height. A countable sequence of separately available codes cannot be chosen by an appeal to ambient countable choice in ZF. Lemma 1.2 in D2 already uses a separate constructible level for the map and a single countable hull in the inner model with the real parameters. The release retains that proof. F01 gives the arithmetic table conventions, and A01–A03 and A30 check invalid inputs, the quantifier order and both directions of the intended separation.

**R06 · Preliminary reduction and singular lengths.** N1, N2, N5, D1–D2. A raw union at a singular limit need not be closed, and one pure reading per bound would not supply the simultaneous table used to preserve the ordinal traces. D2 already contains the active-index schedule, the bounded endpoint proof of pretameness and the diagonal argument. The release rechecks the collapse alternative, cofinal-activity cofinalities, strict name sizes and the table for simultaneous lists using R02. See A06–A09 and A14–A16.

**R07 · Endpoint recovery and circularity.** N3, N7, N8 and D1–D2. Recovery only in the full constructible universe over a real would miss the assertion about individual levels. Assuming the final string satisfies (R) while proving that same fact would also be circular. D2 separates the height-local rule in Lemma 6.2 from the verification at limits in §9. At a collapse one transfers (R) only for a prefix already present in an earlier condition. Ground cofinality is used in the direction (9.1), without assuming its general absoluteness under collapse. The release rechecked this step with the replacement index, both cases of (E), and the pending bottom forcing. See A10–A12 and A16–A17.

**R08 · What must lift.** N9 proposed an algebraic condition for isolated lower changes. N4 replaced it by a lift for an extension of a full projected condition. A lower change alone may demand records incompatible with the current upper term. N4 also specifies that a splice restores the earlier restraints and must split on an event known at the appropriate earlier cut. These repairs were incorporated into D1–D2. The release rechecked them in the raising of cuts, shared-label amalgamation, dense restrictions, the relative support calculation and the inverse limit. See A13, A18–A26. In particular the shared part stays shared when released by a shrinking base event.

**R09 · The generic filter may not arise by projection.** N5 and N9. An amalgamation argument by itself does not compare a set generic found inside a class extension with its canonical two-step presentation. D2 proves the relative support lemma and the two dense comparisons in §13. Checked positivity using an antichain, equality of supports at the smaller cutoff, the second cutoff for comparisons, and equality of the induced base and set generics. The union truth argument depends on the comparison only for regularity. See A20–A23 and A27–A29.

**R10 · Matching unused labels.** D2, Proposition 14.1. The phrase about using identical labels could suggest an inverse injection when the larger presentation has extra labels. The released proof indexes by the larger labels, assigns zero to unused parts and explicitly unmixes to the original source labels with the original injection. Checked the two routes to the smaller model and the proof of equality of the intermediate real sorts at the specified cutoff. See A19, A24, A29.

**R11 · Exact requests and dependent choice.** D2, Lemmas 15.1–15.3. Entries allowed solely because they are incompatible with the initial condition have no obligation to provide witnesses. The release explicitly discards them before selecting arrows. Predensity below the strengthening survives. D2 already handles the separate difficulty of collecting one coded sequence in the presence of nonstandard integers. Checked the step uniformly over all ground indices, the increasing cuts, (E) at the limiting successor, and the difference between the internal sequence and the later external chain. See A25–A27.

**R12 · Full regularity in the union.** N5, N9 and D2. Avoiding the old reals does not make a new real set-generic over the first stage. The two-cut comparison and the two cases of Proposition 17.4 address this. Lemma 17.1 needs one Boolean value valid for all later generics, so uses Theorem 13.4 before passing to the coded null or meager cover. Checked the code witnesses, persistence, countable antichains and all later branches, including parameters. See A23–A24, A27–A30 and F05.

**R13 · PDF destinations.** In the first release build after D2 the two manually tagged conditions in §5 generated a duplicate automatic destination `equation.5.2`. That build was rejected. The release uses unnumbered display environments with explicit tags for (R) and (E). Final checks included a clean rebuild and inspection of the PDF destinations and pages. See V03.

## Disposition

The release retains the conditional consistency statement in full. The source issues were resolved by a published reference or by arguments included here. The disagreements and limitations of the earlier approaches are not additional hypotheses of T2. The assembled argument was checked again at the scope of A01–A30 after the substantive changes. No known required premise, source verification or computation remains outstanding. These are author resolutions, with the review limits in [V01](RELEASE.md).
