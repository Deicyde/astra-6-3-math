# SV findings and change record

Review scope is author-only. The record includes self-objections, source discrepancies and the request to explain the mathematical dependence on Vaught. No outside reviewer report on this project was received. The upstream registry's editorial record concerns a different object, the proof of V alone. See the [formal record](../formal/README.md). No lack of response is used to settle an objection.

## Version bindings

These SHA-256 digests identify the actual versions examined. D0–D2 are unreleased working snapshots. Their observations are retained here, with the complete replacement in this release. They are not certificates of verification of later files.

| Version | TeX | PDF |
| --- | --- | --- |
| D0, initial 16-page draft | `eba50ceaa0746eed55f3e9e715f9bcc25d63557cc9bb30b292c7233bc8bb6340` | `ff2b788cbbcedecc18e1dfcbafa52d535bde7b76cd96f8863ecd31565f36637f` |
| D1, 19-page intermediate typesetting | `0219444f65272a24b52ddcba3171795cc3d3ac2d9176fb95de22983ae36983e8` | `2d17fedb3e577979fe68a7f4343ec89732ae764a7d33f113684b57c05960bdc2` |
| D2, earlier 18-page release candidate | `21531cd8958bca6aff79de5720fc229a4a8637b8f2ac161b43fe96008a42bd88` | `7569379ab3b76ee5a25330c2e666db6d21aa77587e378d5d2dab73026f75cbda` |
| D3, 23-page v1.0.0 | `cf0039e0cbee529de3ddd19671d7a5654b5c60bcea6066cf9403ee3cd17d4899` | `81d24fd910b4e4b8879959e2f1fd1a256dd0b4890e0fe68971a981144c2324e7` |
| D4, 25-page v1.1.0 | `51ed8b8e2d67df929a11dd5b5ab08a97c0294a0a2e62c347fffe834a827567f3` | `6265d3fd9763f0e9c07df419d3c8376a2c2d87b32d93066233bc7a72a7c37b42` |

The [source register](SOURCES.md), [claim inventory](CLAIMS.md), [supporting arguments](DETAILS.md) and [computation record](COMPUTATIONS.md) are bound by [SHA256SUMS](../SHA256SUMS). The version labels in this file identify manuscript snapshots. D1–D9 in the claims inventory instead refer to sections of the supporting arguments. F01–F13 retain their original scope and page references. The [earlier files and verdicts](https://github.com/elliotglazer/astra-6-3-math/tree/60bae1401a5cc04a1ee7f4004576f6ada9fefbd8/smoothings-and-vaught) are preserved.

## F01. Dependence on the Vaught construction

**D0, Lemmas 3–4 and Theorem 1.** Does knowing a family with $\aleph_1$ types suffice on its own? No. That would provide no upper bound on all smoothings. The proof uses actual thinness to obtain countably many labels, and needs an action on **all** paths of a single countable structure. D0 already contained a direct branch proof in an appendix. D1 made this the proof and removed dependence on a theorem in a first-order preprint. D2 retains explicit credit for the path method and gives the reverse Scott-sentence interpretation. Checked C01–C09, C24–C26 and C33–C35. The converse is about cut actions. It does not assert that every manifold counterexample would refute Vaught.

## F02. Status of the infinitary theorem

**D0, Theorem 1 and Appendix B.** Citing only the October preprint would leave an unpublished input under the stated protocol. Its §1.3 says that three major proofs are omitted. Resolved by giving [a linked proof of the exact input](../formal/README.md), with an independently stated project interface and fixed source and dependency trees. The upstream challenge template contains a placeholder. Only the actual solution and its dependency closure are used. D1 and D2 separate the ZFC implication from V from acceptance of the formal proof of V. There is no claim of a formal translation into ZFC. Checked C01, C02, C04, C08–C09, C25–C26, C29 and C33–C35. Verification results have their own [record](COMPUTATIONS.md).

## F03. Stabilization and noncompact ends

**D0, Lemma 8.** An existence theorem with an unspecified stabilization could require different factors for different smoothings. A homotopy of a noncompact core need not be proper, and a moving frame over one compact part might not extend globally. D0 already included the compact correction using transport on the entire core. D1 and D2 identify S11 and keep this argument with a uniform bound. D5 details the normal calculation, countably many general position requirements, and why compact sets suffice for equality of the inverse maps. Checked C20–C24. No inference that an arbitrary homotopy equivalence controls ends is used.

## F04. Missing classes from infinite support or unmarked diffeomorphisms

**D0–D2, §§2–4 and 6.** Formal triangular elimination along an order lacking a first element could require infinite columns. Imposing only a finite support condition on characteristic classes could instead lose valid smoothings. The explicit inverse in C10 corrects zero columns using only original nonzero ones. D1–D3 of the supplementary arguments distinguish direct sums and dual products and verify the integral diagonal obstruction and the actual realization of generators. The upper bound uses all smoothings and all diffeomorphisms by C20–C24. The original column formula survives these checks unchanged.

## F05. Integral coefficients and source versions

**Source check for D0–D2, Proposition 6, Proposition 7, §6 and Appendix B.** The number 3.12 for Hatcher's old projective-space calculation names a different item in the revised text. The 2015 concordance and the actual Theorem 3.19 resolve this. A retyped text of Milnor–Stasheff found during the audit displayed a wrong final bundle in the stability formula. The published scan at p. 174 says adding trivial summands preserves the class of the original bundle. We checked the integral Chern sum formula separately, and $a_2=1$ in Milnor's p. 73 remark. No rational invariance or unrestricted integral product formula for Pontryagin classes is used. Rechecked C12–C18, C23–C25 and C30–C32 against S03–S07.

## F06. Rank, gluing and the improved dimension

**D0 to D1.** D0 used the full eleven-dimensional mapping telescope and obtained $n\ge48$. No error in that bound was identified. In D1 the prism interiors of ten-simplices were removed above first appearance. A retraction onto a union of bottoms and sides is verified on each finite truncation. No deformation retraction of one infinite unbounded prism is required. D2 and D4 of the supplement check the ambient triangulation and classifying spaces. The resulting numbers are $21$ for the base and $23$ for the minimum extra rank. D2 of the manuscript uses stable microbundle triviality directly and only finite topological rank tests. C17–C25 and C29–C32 were rechecked at the smaller rank, including $n=44$. The paper makes no optimality claim.

**Change of proof.** D0 appealed to the smooth lifting classification for existence and separately constructed actual atlases. D1–D2 use the total-space construction for existence as well. A stable topological zero alone would not suffice for the chosen rank. S09 ensures injectivity on the finite Moore space and S10 gives triviality by homeomorphisms of whole fibers. Their agreement at the wedge point, continuity in both directions and the simultaneous smoothing are checked in D3 and D7 of the supplement. The product theorem is still required for the converse.

## F07. Realization of all branches and rank amalgamation

**D0–D2, Appendix A.** An arbitrary expansion of only the intended branches could introduce many more types. Closing a block could also cause an infinite recursion if the rank bounds changed. Checked that the label pool below a proposed top stays fixed and new requests use strictly smaller sizes. One-sided edges impose no unbounded supremum when amalgamating over a finite configuration. A closed inclusion protects undefined images. In comparing branches one must extend the old target tail at a common finite cut, which is justified by eventual merging of finitely many representatives. See C03–C08 and supplementary D8. These checks retain the earlier direct argument and make it the load-bearing proof.

## F08. Regularity on the full code space

**D0 to D1–D2, §7 and Appendix B.** A bijection between the two quotients alone supplies no Borel reduction. D0 contained the continuous family and a reduction from the branches. D1 adds the reverse Borel map for arbitrary atlas codes. It uses analytic tests for the seven possible values via comparison diffeomorphisms, the finite cycle argument and separation. D2 retains the argument. Invalid codes are put in one additional class only for the ambient Polish-space application of Burgess. The published formulations in S12 replace reliance on lecture notes. Rechecked C27–C28 and C30–C35, including CH, the empty code space and finite $I$.

## F09. Count spectrum and title

**D2, pp. 1 and 10.** Added the consequence listing all the positive counts on simply connected Euclidean open sets in each stated dimension. It uses C24–C25 and C28–C29. The empty distinguished suborder supplies one class. The claim allows the last two entries to coincide. This is a consequence of the same realization theorem, with no new hypothesis or change to the title's count.

## F10. Production and reproducibility

**D1–D2.** Long paragraphs and section breaks left very short carryover pages in intermediate typesettings. After reflow the complete D2 PDF is 18 pages. The author inspected all renderings. Fontconfig reported no default configuration in the local compiler environment. Poppler also warned of unavailable display fonts Symbol and ArialUnicode. The PDF font dictionary contains neither. Its only unembedded fonts are the standard Helvetica faces in the running heads. The body and mathematical fonts are embedded. The rebuild reproduced all page rasters at the stated comparison size. These are production diagnostics. They do not validate a proof.

**Formal environment.** The first attempt to download Mathlib's build cache could not connect from the restricted build environment. The official cache was then obtained for the pinned roots. The source build reported a deprecated Mathlib import in the pinned upstream module `VaughtConjecture/TypeTower/FiniteMasterScheduler.lean`. This is a naming warning. No upstream source was changed. The project uses the precise theorem and the axiom and export checks described in [COMPUTATIONS](COMPUTATIONS.md).


## F11. The effective form of the example

**D2, p. 2 and Appendix A.** Does countability of the tables make the manifold computable? No such inference is available. Listing just the realized finite tables could require testing a condition on infinite models. This was a question about an additional property. No such property was assumed or claimed by D2. D3, Proposition 11, uses the named sentence and locally legal finite records. Infinite diagrams meet every extension request, so even records that have no infinite continuation may be admitted at finite stages. This avoids the realizability test. For the potentially unbounded function and ordinal quantifiers the complete reductions are on pp. 20–21 and in D9. In particular truncating the shifter without requiring bottom images on an entire block would leave a gap at the omitted thresholds. That condition is included and used in the extension proof. Rechecked C03–C09, C11–C12, C19, C24–C25, C33–C35 and C36–C43. The main theorem and proof in D2 never needed an effective presentation.

## F12. The exact Lean input

**D2 to D3.** A closed existential theorem does not identify a particular witness for use in an effective construction. The earlier replay of the general input alone accepted `Smoothings.spectrum` with 21,322 theorem records, export SHA-256 `a8c79c01bc96c5e07dfeb9efbcb1c1e1097a66ce18dd8d3aca66fc198ea99b1c`. The D2 project Lean file had SHA-256 `e400a17bb660a3fe22417d648b91b3818d56d76c7da9bf9d04ecbbbf6edd75eb` and the replay program `e08bd06a903fb68b2da7e9a4a9cfa4f5bbf47ff4d63e20cba9a901961ff8a486`. Neither earlier check is used as evidence for the new interface.

D3 also proves the specific sentence's three clauses and includes its semantic equivalence in the export. During development a direct introduction of a distinctness hypothesis failed, since the upstream thinness goal is equality from isomorphism. Lean reported a tactic failure and the whitelist detected the resulting recovery axiom. The corrected proof introduces the isomorphism and proves equality by contradiction from distinctness. Re-elaboration, the two axiom lists, the negative target and both proof replays passed on the final file. See [output](lean-result.txt), C01, C37 and [the definition comparison](../formal/README.md). No terminology here extends formal verification to Appendix C's decision proofs or to the manifold.

## F13. Exact containment, connectivity and the last recheck

**D3, pp. 1, 18 and 21–22.** Enumerating inner boxes alone would leave open-ball containment undecided at exact tangency. The rational finite-face calculation handles minima on proper subfaces and gives a computable rational squared distance. The first vertex and the origin give known points on opposite sides of the membership test. The last 23 or more free coordinates give path connected complements for a cofinal compact exhaustion. The example is simply connected by C12 and C19, and C43 also checks the countably generated nonzero seventh homology. No assertion of contractibility follows from simple connectivity.

The last author pass checked the claims on the title page, the order of dependence between C23, C24 and C30, every downstream use of the finite records and the unchanged general proof. The renderings of pp. 2–17 are pixel-identical to D2 at long side 1180. The new front page, Appendix C and references were inspected after reflow. The complete final rebuild and the scope of the optional finite tests are recorded in [COMPUTATIONS](COMPUTATIONS.md). No known required check is outstanding at this version. The remaining limitation is author-only assessment of the informal work.

## F14. From manuscript D3 to the AMS preprint D4

**Exposition and proof dependencies.** D3 opened with release information and relied on a separate step for its page headings. D4 uses a standalone `amsart` source. The abstract and introduction state the cardinality, the role of CH, the orbit realization, the characteristic-class description, effectiveness and the complexity of diffeomorphism. C01–C10 and C23–C25 give the two principal conclusions. C15 identifies the functional using the natural Ext isomorphism. C30–C35 give the atlas claims, and C36–C43 justify the effective example.

The author checked the added arguments on the cellular diagonal, the integral coefficient sequence, restriction to the infinite wedge, the two ends of the real K-theory exact sequence, and the rank and normal bundle arguments against C11–C22 and the corresponding details in the supplement. The compact correction and the uniform bound in C21–C24 remain necessary. The proof of the spectrum retains the empty-order case. The new organization of Appendix A keeps both directions of the diagram classification. The continuity statement made explicit in Corollary 10 was already proved in C31. In Appendix C the displayed implication for bountifulness has the two antecedent witnesses universally quantified as in C39 and D9. Theorem 2 is independent of (V), which supplies the example in Theorem 1. The effective variant uses the same specific sentence as D3.

**Dimension convention.** The old C12 wording “maximum cell dimension ten” could be read as requiring a ten-cell even for the empty order. The construction and its proof have always used an upper bound. The empty order has no Moore factors or comparable-pair products, so those homology sums are zero. C12 now states the upper bound explicitly. C19, C24 and C29 require no nonzero group in those degrees.

**Production and scope.** Two trial typesettings produced a math-shift warning in a PDF bookmark and a pdfTeX font-expansion warning. The heading now uses ordinary text and font expansion is disabled. The author inspected the rendered manuscript and repeated the standalone rebuild on the final files. E2 checks embedded fonts, the outline, links and all 25 pages. The compilation and integrity checks concern the distribution. The formal proof checked in E1 and its interface are unchanged. The revisions have received author review only. No new independent mathematical review or formal proof of the transfer is claimed.
