# Findings and revision history

[Claim inventory](CLAIMS.md) · [Background proofs](FOUNDATIONS.md) · [Sources](SOURCES.md) · [Release](RELEASE.md)

## Evidence and chronology

The identifiers below refer to earlier objects. The SHA-256 digests identify their original bytes. Current files are bound to [SHA256SUMS](../SHA256SUMS) and the tag. Prior review is evidence about its prior target only.

* **KA** was the earlier finite-game manuscript. **KB** and **KP** are the TeX and PDF of the later diagonal manuscript, the basis for this release. **KE** and **KC** are the notes on enumeration and constructible cuts.
* **KR1** checked the first bad game and the local determinacy requirement. **KR2** reviewed a 12-page diagonal draft, found the main implication supported and requested explicit conventions for the syntax and replay. Those reports do not specify the reviewed source hash. This record cannot equate that earlier draft byte for byte with KB. They did not review the new Appendix A.
* These are earlier mathematical reviews in this research project. They are not human or cross-family sign-off. Earlier draft names and evidence hashes are retained for traceability. Private exchanges, raw transcripts and side projects are outside this release.

```text
KA    77c531b0cb0e73217453239e25d55c288caf2e58949ca7bd6f12d27b876069b2
KB    92e412cfdecedb9fee948f7caa63e67e00eede74932931b84943df512af688b2
KP    94f7aaffc068e9328b5cb003863ac63d4b8f640b7b71be684c212c12ca471cbd
KE    e7d308b921fb96f44e55ec138c6fbb01c0559add03011f7826f266777931427d
KC    8decae79c55bfd6b5654ca120267d3299d95856a4749d185d8bb261ca997ea7f
KR1   6ac09a180e14d58ecf31080e2d94a1049c5407d0920e6d61d05b5cdee10fc0f9
KR2   3710a4da55929f7f1e3e4ba43411e48c3fda092bd5d87a5b1c23415b52be81e4
```

## Kripke–Platek findings

**R01 · Scope of the vacuity implication, KA–KB, KR1–KR2.** The concern was that the premise about tightness might already contradict consistency of the stronger theory. It does under the specified block bound. The contradictory extensions of $T_s+U$ are themselves extensions of $\mathrm{KP}+U$. Corollary 1.2 and K13 state this directly. This says nothing about arbitrary tight extensions inconsistent with those stronger axioms.

**R02 · Uniformity over $U$ and the finite choice index, KR1–KR2, KE.** Coding an arbitrary external axiom set inside $W$ or letting the enumeration depend on its own fixed point would be unjustified. The formula list is fixed with a variable $z$. Only then is the joint substitution code formed. Each finite fragment uses the initial bits of bounded-complexity truth. K01–K04, K10 and K11 explain why $s,k$ may be fixed externally and why $U$ need not be computable. The positive choice-free step is the explicit reconstruction of the three labels at levels $s+1,s+3,s$. No assertion is made for an unbounded choice index.

**R03 · Nonstandard diagrams and rank assignments, KR2, KB §2.** The original ordinal labels in $W$ do not supply the internal ordinals of the constructed model. Use the two universal minimality tests with rank comparison atomic, finite tuple conversion in each direction, and the reconstructed model's own ranks. The release makes the fixed truth bound explicit. Rechecked K02–K04, the sign selection K11 and the many-game version K14.

**R04 · A class response is not a set strategy counterplay, KR1–KR2.** The obstruction is a constructible strategy **with a rank**. A proposed class response supplies all internally finite prefixes using induction. The resulting definable descending rank class contradicts least-ordinal selection. This was present in KB. The release explicitly restricts the sign and gives the zero real as default. Rechecked Lemma 4.2, Proposition 5.1 and the first step of §6 (K09–K12).

**R05 · Finite determinacy, KB §3, KC, KR1–KR2.** The local-cut argument was already available. Its quoted finite determinacy theorem was in an unpublished draft (S03), a source qualification issue. The new Appendix A proves the sufficient finite bound. The author check included the case of terminal outcomes, acceptance when the second player is offered all unchallengeable points, dependence only on earlier strategy values, eventual stabilization after a finite lift and the single-alphabet bound for countably many covers. The final clopen argument handles winning terminals before continuing by well-founded recursion. Rechecked K06–K12 and K14 with this proof. No assertion of determinacy for arbitrary Borel codes in one cut is needed.

**R06 · Constructibility and collapse, KB §§3 and 8, KC.** Transferring a stronger Separation scheme through an identification of weak systems would require checking the exact conventions in S04. The release proves KP inheritance, the ranked-hull collapse and the Power Set argument directly. Full Separation is used in the outer minimal transitive model to form the set of constructible subsets. Collecting their histories bounds their levels. The application only asserts the required bounded-Separation theory internally. Rechecked K05–K06, K09, K15 and the ordinal-choice instance of K13.

**R07 · Oracle arithmetic and the return label, KR2, KB §6.** Internalizing the replay must not assume induction for the substituted predicate in a weak finite fragment. The number-coded oracle computations are interpreted through the integer isomorphism with the cut. Label $2m+2$ represents integer $m$. Integer $2m+2$ itself has ambient label $4m+6$. The distinction is now stated at the replay. Rechecked both signs, the double return and every fixed pair of indices in §7 (K12–K14).

**R08 · Continuum many classes, KR2, KB §7.** Pairwise different completions alone would give no lower bound of continuum on the number of classes. The odd bit positions separate the families. Countably many parameter-free interpretations per complete theory bound each class from above, and the infinitely many signs give the lower bound within each family (K14). Optional statements about self-interpretations are not part of K3.

## Status of the tagged text

R01–R08 are resolved within the stated scope by the arguments above. Earlier arguments are distinguished from new changes. No favorable assessment has been transferred to a different digest. The assembled paper, including the new Appendix A, has author verification only. No unresolved required mathematical input or source application is being deferred.
