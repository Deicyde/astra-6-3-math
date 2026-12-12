# Findings and change history

**Version 3 · December 12, 2026 · author review only.** IDs refer to the [inventory](Inventory.md). This log records the earlier substantive objections and the scope of the new checks. All predecessor hashes below are SHA-256 of the original local bytes, before any release line-ending normalization. Earlier working papers and reviews are identified for provenance and are not needed to check the current proof.

## Provenance

This project grew out of Elliot Glazer's work on the full standard system in ZF and the subsequent collaboration with Astra on Scott's problem in ZFC. The [2024 MOPA talk](https://nylogic.github.io/mopa/2024/02/27/explicit-models-of-arithmetic-do-not-have-full-standard-system.html) gives background on the earlier setting. The present Cohen and tournament arguments were developed within that collaboration. In particular the binary-prefix pairs and simultaneous row bound were in the Cohen note before the comparison with a [separately shared random-forcing argument](https://gist.github.com/angeris/ca22e7acda2aa920e168cc8c925b89bd). That argument also uses the pair incidence pattern and simultaneous overspill. Its measure estimates, dominating family and almost disjoint construction are outside this paper. It is neither a dependency nor independent review of these proofs. No priority claim is made.

| ID | Earlier item | SHA-256 | Scope at the time |
|---|---|---|---|
| V1 | Tournament draft v1 | FFBBA86698AF4AA03EF4AA68DBB0911A38F3EDECFE4BD6F9708A5D15C9732E6E | Initial proposed proof using a larger forcing. |
| A1 | Author audit of tournament v1 | B51CBE4113EAA994DF68F8C516B5BD14E3BD13BCA51995C76B2F1711CBA1C15E | Found no fatal gap. Specified missing explanations, a false stronger invariant, two strengthenings and a separate extension result. |
| V2 | Tournament draft v2 | 8D3118BB13DA63DA5DC42E66EDB68546FC9A271001B049C223CAED5C592C494C | Incorporated the audit and the smaller forcing. |
| X1 | Inner reals note v1 | 71987D3B44B7A3E7F8D7C67E7FEABEA7EFE2EA21D2EC741DE6E94596588A9699 | Standalone Cohen proof using category for separation. No outside review. |

## Findings ledger

Each disposition is an author resolution for the current release. The evidence consists of the specific arguments indicated, with file identities recorded below. No response from an external party is presumed.

| ID and version | Objection or issue | Evidence, disposition and affected claims |
|---|---|---|
| A01 · V1 | A standard block could need nonstandard width because its numerical variables have much larger indices. | A1 reconstructed the induction. V2 and §6 now state independence of the later restrictions for every earlier prefix. Variables are sized in increasing order, eliminated backwards. Only earlier domains affect the bound. Rechecked R5–R8, T10, T2 and T3. |
| A02 · V1 | Sorted subsets might miss ties or high ranks. Independently filling missing slots could violate the common word. | V2 and Lemma 15 use the extra $s$ points above the retained part, one weak order at a time, and complete the injection at the representative before substitution. The diagonal is discarded. Rechecked R5–R8. |
| A03 · V1 | Overspill over formulas or arbitrary objects could use nonstandard truth. External injectivity need not be provable internally. | V2 and §7 use the arithmetic predicate $G(L)$ on bounded normalized tables and a second initial-segment bound. Cantor pairing is explicit. F2, R5 and R6 justify the use inside the base. |
| A04 · V1 | Assignments to two children cannot always be pulled back to a single parent. Activation can also introduce new inequalities. | The unrestricted invariant is false. The proof only requires nesting after the particular finite context stabilizes. V2 and Lemma 16, equation (4), give this version and the projection inclusion. Rechecked the restrictions, all disagreement visits, T10 and T3. |
| A05 · V1 | The diagonal choice might require one bit for all tuples or knowledge of all later types. | The data in the least-restriction search are from the present state. A separate bit is chosen per specification. Earlier disagreements persist by (4). Incorporated in V2, checked in R7–R8 and T10. |
| A06 · V1 | Common contexts might tacitly identify the repeated old vertices, or imply a directed elementary system. | Early ordered sums preserve both subcontexts. Only the term traces need inclusion. The separate proof using a repair gives a global system exactly in the positive case. Incorporated in V2 and §8. |
| A07 · V1 | Extending an already combined support would forbid the fresh cycle. | The originals are extended directly. V1 already distinguished this. V2 and Lemma 12 use a reflected rectangle on $\omega_2$. Checked both cross-column overlaps and exclusions, the table below the height, and the four original order requirements. Rechecked R2 and T2. |
| A08 · A1/V2 | Might the fixed-model example refute realizability even at $\aleph_1$? Must an extension contain the prescribed pair traces? | R1 repairs the sequence if old orders may change. In §9 the old comparisons are fixed exactly in any elementary extension. Only membership in the common omitting ideal is needed for the discrepancies. Rechecked T3, including the external separator with varying lower vertex. |
| C01 · X1 | Single-row overspill does not give one simultaneous comparison on infinitely many rows in countable coinitiality. | Lemma 8 applies overspill once to the initial segment of (3). Bounded row indices and the coded stabilization threshold are both essential. The three separate coinitiality cases in Lemma 9 use no saturation. Rechecked C5, C6 and T1. |
| C02 · X1 | An arbitrary PA code or support could encode extra information through a third vertex. | Lemma 7 uses a row outside all other supports by finite triple intersections. The two image conditions coincide even though the automorphisms differ. The fixed names come from the respective observed factors. This v3 replacement for the earlier Borel argument needs no regularity of the chosen model. Rechecked C1–C5 and T1. |
| C03 · X1 | A quotient translation may change many generators. Homogeneity alone does not preserve a parameter such as the union name. | Lemmas 5–6 explicitly recover each finite tuple after a ground translation. The group fixes the first factor and preserves the union. Finite parameters are reduced by hierarchy induction, with uniqueness included in the bit assertion as in F6. Rechecked C2–C3, T1 and the ultrafilter consequence. |
| S01 · v3 | Numbered preprint references alone would leave a published-source dependency unchecked. | The numbering is used for history and the definition. Proposition 4 and F1–F6 give the required arguments internally, including the finite word theorem. See B1–B2. No mathematical dependence on inaccessible final text remains. |
| P01 · v3 | Compiling with a fixed timestamp changes the binary hash. | The release copy was rebuilt from LF source at the fixed epoch. Compared all 15 rendered pages at the same scale to the visually checked build. All page images matched. The release PDF hash below supersedes no earlier mathematical verdict. |

## Final author check

Rechecked the two proofs as separate implications and read the front matter against P, T1, T2, T3, T10 and I. The distinguishing quantifiers are outer-universe nonrealizability, arbitrary containing models, and extensions of one given old model. Reviewed the replacements and downstream claims listed above. The argument for the old positive result and the auxiliary proofs in the supplement carry their own mathematical burden. There are no outstanding required source checks, unresolved mathematical premises or known open findings for the stated scope. The same author performed these checks. Outside review and formal verification remain absent.

| Checked v3 item | SHA-256 |
|---|---|
| TeX | b1a6b8d118d782ffb0c0fb2831902e5f7f1ee0964cd0a1b5f61cd17a7cc6aa47 |
| PDF | d416cd38f2edbd65701f328037f4d7e7ddabddaaae3f6cd01f79a24a243535f1 |
| Proof supplement | c19ade4679e0a210f9edcda44a875ec24040be93352a43f99c77a6088f67703b |

The remaining records and checker are bound through [SHA256SUMS](../SHA256SUMS) and the release tag. Future corrections should append a finding and a new review scope rather than assigning these verdicts to new hashes.

### Packaging recheck P02

A concurrent repository initialization led to moving this release under its own project directory. The first check after the move found a stale checker path. The checker and one relative supplement link were corrected. The earlier supplement digest was ca739786109e95ff3aa8e3b51a8532a16b0eeaab9ceb3e023ae3cee2bca6982d. Its only content change was the link target. The earlier fixed-time PDF digest was 186720a50c96a30aae1a85db4d17bced888c4a1a2057e9c3b6a4b433d1ecc078. Rebuilding from the final input path changed the binary digest. The TeX digest did not change. The new PDF matched the previously inspected rendering on all 15 pages. The table above identifies the final reviewed inputs. The release checks cover the corrected paths.
