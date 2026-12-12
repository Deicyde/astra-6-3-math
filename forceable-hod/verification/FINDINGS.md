# Findings and changes

**Author dispositions for [v1.0.0](RELEASE.md) · 12 December 2026**

The C-numbers in this ledger refer to the [claim inventory](CLAIMS.md), which gives source lines and consumers. S and A refer to the [source register](SOURCES.md) and [supplement](ARGUMENTS.md). The closing review covered the assembled text, including the downstream claims affected by each repair. The opinions below concern different versions. The closing judgments are the author's. There is no outside or formal review of this release.

## Witnesses to the revision history

All digests here are SHA-256. Earlier files are identified to delimit what was checked. The public mathematical evidence consists of the arguments and tests below together with the linked release files. Private working files and communications are excluded.

| Version | TeX | PDF |
| --- | --- | --- |
| D1, saved 41-page intermediate draft | `82bff42d1572b3322c966328069c5d57b0ab531a81353f4fa77e5da0bbc8a80a` | `beae48a91446d29401f51dbe1d5e0c00ad92c364c295ba9505cfcbc6c37f4bed` |
| D2, frozen 45-page referee copy | `b72ebb1e08678952745f972e492b32bdff03d64164de6c70a18211c63f09fd88` | `3e83e79eb1fc0d7dd90dd012476a74bf5ed76bc9b4a5ca1b2ab2d346f4eddee9` |
| D3, 45-page release | `b1ebfb75fa7060e67f6a5145fe84cdd0bb5b86aeaae3062a2ab2294da639a1e8` | `97e5f1bef07585f56e5c167b118307931ef1cef41384fd1c0e12e7cd8efc3bee` |

* **Exploratory work.** E05–E28 include mathematical tests, counterexamples to earlier approaches, partial arguments and construction notes. Several results there were conditional on a tower or on successful activation. The final checks are against D3. No working note is used as an external theorem.
* **Early reports E01 and E02.** The reviewers examined the evolving text through §10 around 01:10–01:19 UTC on 12 December. Both reported no fatal counterexample under their stated interpretations. Both raised issues about bounded reductions, the auxiliary run and the interpretation of projected names. E02 recommended specialist review. D1 preserves the older approach to the metamathematics. Its digest identifies the backup, without assigning the reviewers a later snapshot.
* **Integrated report E03.** On the 17:57 Pacific draft of 11 December the reviewer identified a missing deterministic choice in restoration. The rereading of the 18:10 revision recorded a repair and no countercondition to the mixed or simultaneous extension arguments. This included the revised club argument. The reviewer did not independently verify all sources or the consistency proof. The intermediate files are identified by revision times in the report, whose digest is below.
* **Fresh report E04.** A separate same-family agent read the complete D2 TeX without the prior notes and reviewed the rendered argument on pp. 21–28. Its closest scrutiny concerned Sections 3–7. It recommended **revision before acceptance**, found a counterexample to a weak reading of the intersection rule, and found no fatal flaw in the needed conclusions. It checked the dependency order of §10.4, without a formal derivation. This verdict is retained for D2 only.
* **Closing review.** D3 incorporates changes after E04. Its hashes agree with the final version record E29. The Protocol A pass retained the manuscript and added the linked arguments A1–A6. The review of D3 with those arguments is author verification only. Acceptance by a journal, a different model family or an external specialist is not claimed.

## Objections, tests and dispositions

### F01 · Other grounds and mixed factors

**Exploratory versions and D1–D3, E01, E02, E06, E10, E20, E22, E27, E28.** A decreasing chain of grounds alone leaves room for incomparable intermediate models and for a ground at the intersection. Small presentations can sometimes be compressed to data in deep grounds. Existence of separate lifts on bounded pieces does not give a single lift at a singular limit. The solution in C01, C36 and C38–C40 tests an *arbitrary* ground. It contains the persistent codes. A first failure of inclusion is a successor, where a new ordinal set reconstructs the path and the whole upper model from those codes. A uniform small presentation at the bottom is ruled out using fresh paths at arbitrarily large regulars. No compactness or total ordering of arbitrary intermediate Boolean algebras is assumed.

### F02 · The local table and old paths

**Early construction through D3, E04, E05, E07, E14, E26.** A short common branch of decreasing trees need not establish a perfect intersection. An old disjointness test on paths need not be upward absolute. C03–C08 use prescribed splitting nodes, closure along the chosen chain, the next split and the rank-by-rank construction of the seed families. Partial maps have specified domains. New images and fresh ranks are checked together. A common *condition* in the relevant test has an old path, so the old separation test suffices. Only the first-power chain condition on the indicated history is used. No product closure, simultaneous independent copies or general compactness is needed. C30 and C43–C44 were checked with these restrictions.

### F03 · Equal choices on a common gap

**E03, first integrated draft, repaired in the 18:10 revision and retained in D2 and D3.** Two labels can agree on a tree with two nodes at the new height. Choosing different nodes for completion yields incompatible restrictions and may change lower labels, even when both satisfy inclusion. C10 specifies the least node in the fixed enumeration also on the part below the cutoff. The same completion is used in C26. At a limit cutoff comparability and alignment would already give a shorter cutoff. At a successor cutoff failure persists at its predecessor under truncation. This makes the choice reproducible from common data, including with a changed lower prefix. C20, C26 and C27 use this repaired operation.

### F04 · How much fits in a term

**E01–E04, E06, E15, E19, early programs through D3.** A name read at a high endpoint need not fit at an interior cut. A bound on the evaluated string does not itself bound the term. C13, C16–C17, C20–C21 and C25 use small identifiers for bounded data, mixed by antichains in the lower order. Lower expressions are evaluated on their own structures. Same-cut dependencies are proper expression children. A high endpoint is represented locally by a bit where only the case matters. Actual retained trees and certificates are read at the following cut. At the current cut the strings are bounded. Interior pieces are reconstructed from the old label and the lower choices, with the finite boundary information specified in §6. C26–C28 were rechecked with this term budget.

### F05 · A lapse of control invalidates a proposed intersection

**E04, D2, actual defect in the weaker reading, repaired in D3.** Take $k=0$, $n=1$, $\xi=\omega$, fixed support through the cut $\omega$ and trivial successor entries. Append height $j+1$ at step $j$. Control the cut except at $j=1$. For inputs starting with $1$, restrict the full tree at coordinate $1$ to bit $0$ on controlled steps and bit $1$ on the omitted step. Leave the other coordinates full and use the anchor elsewhere, without designations. The change is bounded for the historical order and the controlled stages compare exactly. The intersection over *all* stages starting at the first controlled one has only the root at that coordinate. Eventual control alone cannot justify the recipe.

D3 Lemma 4.3 explicitly assumes $I_j\subseteq I_\ell$ for $j<\ell$ and coverage of every cut in the union of the supports. Thus the first controlled occurrence begins a permanently controlled tail. Earlier entries occur by end extension. C11 and C15 now agree. The auxiliary list in C24 and the selected list in C28 have precisely these increasing intervals. C16, C19–C20 and C29–C30 use only the strengthened rule.

### F06 · The condition alone does not decide the comparison

**E03–E04, D2, clarified and strengthened in D3.** The same long condition can be paired with different controlled intervals and choices of selected top. In C15 choose one $r$ forcing the hypotheses and the support supremum. At cut $i$ decide the pair $(q_{j,\le i},I_j\cap(i+1))$ or absence. Below $r$, each test filter contains a comparison witness for each pair separately. Induct on the strictly earlier restrictions to obtain legal histories before invoking the bounded membership argument. For each $j$ choose a separate $r_j$ in the original filter deciding $(q_j,I_j)$ and below its lower prefix. This needs only finite directedness for each choice. C28 includes the top and selection case in these decisions. No common condition in the lower filter below all the decisions is inferred. Rechecked C16, C19–C21, C24 and C28.

### F07 · Long simultaneous reading

**E01, E03–E04, E06, E15, early fusion through D3.** Descent just on the moving tail would permit cofinally many changes to a single earlier label. C20 uses the second option of C10 to freeze the whole earlier part of every continuing label. The input and the label at an internal cut then stabilize together. The number of changes before freezing is below the active cardinal, including the smaller predecessor bound for the shooting entry at $b+2$. The bounded whole list in C21 is coded in advance, without a new class maximum principle. C23–C25 use exactly this reading.

### F08 · Which bounded lifts suffice

**E01–E02, early chapters, amended by 01:19 UTC and retained.** A single padding of $q$ need not be dense below all extensions of its old prefix. In C19 take all $t$ through the larger bound with $t_{\le a}\le q$. Lift the old tail through a stronger restriction. The projected generic meets the resulting dense reduction. Apply this with bounded supports for the names and the full list of requests in C21. This also underlies the residual forcing used in C29–C30.

### F09 · Universal legality versus forced designations

**E01–E04, E06, E19, D2 to D3.** An admissible tuple can give incorrect candidate readings. Invoking a generic through an as yet unverified condition would be circular. In C23–C27 every accepted proposal is tested and all other inputs have the ordinary rule. End extension, alignment, separation and the required restoration hold on every tuple. Only after this verification is the selected rectangle evaluated on the actual projections. Lemma 6.1(iii) now explicitly says the condition **forces** the designation. C28–C30 need only this conclusion. No unconditional designation on every tuple is asserted.

### F10 · Extra support in the preliminary rounds

**E01–E04, E15, E18–E19, corrected in the early chapters and made explicit in D3.** A selected top may lie below the last preparation entry. The auxiliary pure rounds control the extra support too. C24 takes the initial condition $B_0$ fixed, puts the lower witness below its prefix and forces the first term to be $B_0$. This gives literal extension there. Later comparisons can be witnessed separately, giving membership for each by density. The countable length is below every active regular. The stems and heights interleave and the closed splitting levels retain both successors in the intersection. C25–C27 therefore have the necessary genuine extension and public history.

### F11 · Collisions on a hypothetical input

**E03–E04, E06, E12, E19, E21, D2–D3.** A bound on exceptions for the requested path alone is insufficient. Consider three collisions in a retained piece. If the last designation is available, its old input is decided and exact alignment identifies the lower label. The third acceptance test leaves at most one earlier exception. If only zero is available, the old lower label is the anchor. With two or more new bits there are ordinary continuations. Two earlier one-step exceptions would violate the second acceptance test at the later one. Thus there are at most two collisions per piece, with finitely many pieces by strict decrease of endpoints. Truncation keeps the last collision or uses its lower label directly. The deterministic choices of F03 and separation on a final interval then apply. C26 checks this on all tuples. C27 separately checks success, including the two-step zero case. Rechecked C28.

### F12 · A new terminal cut

**E03–E04, E06, E18, D2 to D3.** Merely increasing selected tops can leave an uncontrolled entry at their supremum. C28 chooses each next top above the previous support and the intervening condition. One witness forces $b_j\le d_j<b_{j+1}<b_*$ and equality of both suprema with $b_*$ for the entire list. Thus no earlier support contains $b_*$. At smaller cuts use F05–F06. At the new cut the two selection cases and tops are supplied by small names. First test the new label with a default on failure, then prove its success on the actual projections. No inference from a generic through an unverified condition is required. Rechecked C29–C30 and C48.

### F13 · Strategic closure and the raw endpoint

**E04, E05–E06, E08, E10, E22, E24–E26, exploratory versions through D3.** At a countable limit with trivial tail intersection, two plays can be made to demand incompatible bounds. A second use of an unchanged trace schedule or an unrestricted generic for a reduced product would conflict with these tests. A projected trace can miss a large dense set. C28 chooses a fresh preparation level as part of a *joint* extension. C29 transfers existence for each given short list by density. It gives no winning strategy after fixing the preparation and no raw product generic. C48 proves the obstruction directly. The construction uses neither a product chain condition nor a simultaneous lift of arbitrary bounded responses.

### F14 · Order of the class arguments

**E01–E04, E07–E08, E17, D1–D3.** A proof of the stopping assertion using rectangle truth would presuppose the desired theorem. C18 proves a conditional implication. C19 verifies its hypotheses first for the preparation. C30 makes all virtual choices inside $K_m$ using that residual relation. A single later stage covers any bounded certificate. There is no final lower bound demanded for a run of length $\kappa_m$. C31 computes the atomic relation by bounded prefixes and recursion on set names. C32 applies C18 with predense reductions and supplies the separate bounded-name argument for Power Set. C33, C35 and C41 were checked in this order.

### F15 · Reflection, names and Collection

**E01–E02, E04, E07–E09, D1 replaced by D2–D3.** At a cutoff of countable cofinality, a generic through an externally imposed terminal entry can encode a cofinal sequence and its bounded part need not meet the internal dense classes. Treating the entire ambient rank segment as the desired model can lose Collection. D1 also needed a coherent interpretation of nonstandard names in every projection. These are separate issues. C41 instead reflects the finite list for each fixed target, takes ambient set generics for the orders of the reflected source and interprets that source's names. Each projection starts from the same prepared model. The argument uses fixed definitions with the index as a variable. It asserts neither regularity of the reflected height nor equality with the full ambient rank segment. The first-inaccessible version is an independent set-forcing implementation. The finite-fragment proof is informal. A formal derivation has not been performed.

### F16 · Preservation at cuts

**E02, E06–E07, E12, E15, D1–D3.** Separate small and closed factors do not automatically preserve a guessed history or GCH at a singular limit. C12 and C34 distinguish stationarity of correct guesses from preservation of the individual guessed objects, check closure at the actual predecessor for shooting, and use the specified head chain condition. At singular $\theta_b$, C35 first chooses a successor $n$ with $\operatorname{cf}(b)<\kappa_n$ below the cut. The list of indices for the records at cofinally many smaller regulars is old there. The remaining quotient has size below $\theta_b$. Rechecked the cardinal and short-sequence applications in C36, C39–C40 and C46.

### F17 · Intersection of models

**E01–E04, E06, E10, E20, E22, D1–D3.** Trivial intersection of complete tail algebras does not by itself compute an intersection of extensions. C36 uses a short cofinal list and brings the name indices into the lower model by sequence agreement. A Boolean limsup for each membership test belongs to every tail and hence is decided. Pointed ordinal codes give the model assertion. Rechecked C37, C39–C40, C42, C45 and C48.

### F18 · One path and the whole lower filter

**E01–E02, E04, E19–E20, D1–D3.** Suffix membership by itself need not select a unique earlier path. C37 uses a single rectangle fixing the first nonzero positions for the relevant coordinates. These data and the lower paths distinguish a hit from a miss by eventual membership in the indicated labels, recovering the path at the cut. C38 checks membership by simultaneous refinement with bounded certificates. Old data belong to the persistent core and are available in every tested ground. The resulting two-sided degree calculation is the one used by C40, C45 and C46.

### F19 · Uniqueness and continuity in Appendix A

**E04, E11, E16, unmodified table and D2 to D3.** A symmetric table can leave a first-bit flip uncompensated. Minimality alone gives no uniqueness theorem for the input history. C43 adds a simultaneous separation task at a correct guess, preserving the old requirements. For an uncountable regular $\kappa$ a decision level can have $\kappa$ nodes. The indices queried for a bounded output are bounded for **each fixed input**, by regularity along that branch. No bound uniform in the input is claimed. This is enough for the first discrepancy in C44. C45 uses the modified tables only. Theorem A retains the original inclusion.

### F20 · Size, coding and cofinality

**E03, E13, integrated revision through D3.** A countable name bound alone cannot exclude all countable presentations. C46 uses the countable atomless case and the atomic alternative, and the path bound at larger cardinals. In the single-club witness only tests $\xi<\delta$ are prescribed at the added limit point. The hull argument uses the ground regular cardinal before any change in cofinality. Full preservation is asserted at the top. For larger $\kappa_i$ the stated witness can change cofinality. The parameter minimum, the generic HOD calculation and the forcing minimum were checked separately in C40, C42 and C46.

### F21 · Qualification of the references

**Author source review, D3 plus supplement.** The preprint citations cannot supply an unproved input under Protocol A. S16 identifies the uses, A1–A5 prove the introductory comparisons including the bedrock implication, and A1–A3 give the exact ground assertion in Proposition 10.5. A6 spells out collapse absorption and the hereditary coding step. The tree in the absorption proof enumerates the generic trace on a *ground dense set*. The collapse is chosen for each presentation in turn. S05–S06 and S10 address the narrower $L[b]$ hypothesis, the variable in the genericity criterion and the locator for the intermediate-model lemma. C40, C42, C45–C46 and C49 were checked with these qualifications. No premise is accepted on the strength of an unpublished theorem.

### F22 · Coding by waiting times

**E08, E12, E14, E23–E24, exploratory schedules through D3.** Unbounded independently available choices of the next marker after a fixed list could supply a Cohen decoder. Arbitrarily high hits in the extension do not imply this freedom. C47 uses the two answer families for each bit with an additional later hit, then applies the decision task. On a dense seed the first split past the union of the earlier hits gives a bound on the next one, depending on that list. This directly tests the proposed obstruction without imposing a uniform bound on the heights of all hits.

## Status at release

F03, F05, F06, F08–F10, F12 and F19 include repairs or clarifications incorporated in the paper. F15 records the replacement of an earlier proof. F21 is resolved by the accompanying supplement and source checks. The remaining entries delimit the assertions or give the argument against a proposed obstruction. Earlier conditional construction notes, omitted alternatives and unperformed formal checking do not supply premises. The author found no remaining required mathematical or source check open after reviewing C01–C49. The relative consistency assumption and the optional inaccessible implementation are distinguished in [PROJECT.md](../PROJECT.md).

## Evidence identifiers

The digests distinguish earlier records from the new review. E22–E28 are from 11 December and the other records are dated 12 December 2026. Summaries above preserve the adverse findings even where the old proposal was abandoned.

| ID | Subject of original record | SHA-256 |
| --- | --- | --- |
| E01 | positive referee | `fb8fb53f5c6a5d2e1a1fb97cba8561217319a3399a598718827fcd4af09b29ef` |
| E02 | negative referee | `7029948326db73820fa359527bc7f0b51bbc05c3d0da7198ceba151d4b230d2f` |
| E03 | negative journal audit | `75c38de589cc1e8d1f247ad224430ce6972d9826c7050b038ad173f054bb53aa` |
| E04 | fresh referee | `91ac388296449c86900e383f6bb427510799a7a5db625b97692ffddf30dbbde8` |
| E05 | positive local coder audit | `4a3b7c30dd82790f14120a88ecd1024a241ffde64311ffa161177dd2dfb95969` |
| E06 | positive scrutiny | `2070457903809c32d1f4c2101ff2d985f0babc00c5502ff96b5e93191b586fd4` |
| E07 | negative scrutiny | `241337c81fd5a41783d0883adead2d54fa2a17496d5afb09346c65cf57f0903c` |
| E08 | positive reflection | `fbdb72f60feda4eb1de41a2e8723f7f1db0fb86e0876f9df6c192760ef8200bf` |
| E09 | negative fixed top | `4baa55ef09a74adc7e4a906ba2cb4b2626ba692e32135e16a205fcafc5ac5082` |
| E10 | positive factors | `642fba3b820fd49354fa86284cadf2fa4545b38762d23d492810f25eaed6f852` |
| E11 | positive exact iteration | `b95bbf7aea208327e724df43c93536fbfffd05bf3d77d30eb35f38a4573dc013` |
| E12 | negative diagonal stress | `a05d1d844f5ba2dca83e9d377765c66f381d1918f55c5b5049797c4655fd8d9b` |
| E13 | positive end | `1125379f17fa0eddeb9f3a42ad08cc340cff1c1453dbbfa2659c4445c730d5e9` |
| E14 | positive restoration tests | `19dedf15fd7a023ce1cc3ba32429c1505acd5e6fd0105068aad0be7f7964442b` |
| E15 | negative preparation factorization | `71ef2bec2574a26d0b287b143e5b65b18311985e8197f16165b7ec4c303e9387` |
| E16 | positive local unique history | `1fe00225dcd20d1fc8781b2a3cb49a80cb6bb873c22aad8e706d5422f87595a1` |
| E17 | negative class antichain | `47baeb993853717f86082a2ecd81c98c60fdbe57d364200f8df2904b6c313192` |
| E18 | negative restoration limits | `af295b21236ec7935f5c8b77e6f3681e18c6bbdbfad26b494c68fe5fa2c596a7` |
| E19 | activation by pure rounds | `e346e7f33680574f3c44caf002d8008765f12cfad91bd405f090558a46cebf20` |
| E20 | tower and grounds | `97c01ea4c201015e4f7929587cb74a6cce10971ca6aedc3d683374080e3686cb` |
| E21 | restoration successor | `496f6fae3727dd0d73e9ca1b2918900d3b5783d7443ef05cf0259693d23b7902` |
| E22 | positive compactness obstruction | `fa858a96abf3cf369300e12a2d1fe3b3867742a6b1bb5f4aa8b31f9302fa9d41` |
| E23 | positive marker window obstruction | `71f50af13c44525fea17eaa9e9fab3aa8a56a66c1a99cb60773da73387c6679a` |
| E24 | positive nested schedule obstruction | `3d858e1672611222d37602808f44c48a206ace4816fa79ee3ef7f22fbe5ebd5c` |
| E25 | positive strategic obstruction | `65a6cfde70c2c65cbd96f9795d6b58ca4e259c70df02439e5987961ce8696982` |
| E26 | positive limit square and alignment | `e9cee74ba8237f07bc18bbe89d076556ce8e2ff603341637a0886671bb73a336` |
| E27 | coordinated class forcing | `03c3e189df2cf4961d75eb8e215c64ab0bdd61c329be67f12b2a9b8cac927f82` |
| E28 | presentation parameter and rigidity | `1733d1be4a70ebe0e0241e52e72cc8d7dbd23137adf176ee07cfe07c4d4f23a8` |
| E29 | manuscript state | `4f91a1d86d91b475e2a8272b4571e73425224df5301c5dd5eadb3707bea77c8c` |
