# Findings and change record

**BT-F0 · Scope.** Author review of the five-piece argument for
[BT-T1](PROJECT.md). The available manuscript, earlier build and
question history were checked before classifying the items below.
No additional unresolved mathematical objection was found in the
material available for this release. This record claims no outside review.

| Version | TeX SHA-256 | PDF SHA-256 |
| --- | --- | --- |
| D0, incoming draft | `f4869be6bc9d1d196f5e78fd18c9b8787008ba7358a9317b737fcba49cede35f` | `e6b7b56be226e9511794f21c678bdddd51e22e94a8efd579906c425b028b32ec` |
| D1, expanded determinant calculation | `e32f2d0701acb1ad69a60617a2c6babaa27a75521382fd2ee40a63c1efdf6ac4` | `f5c0eadf294b9e3f13fec20c0adfebe7dbb30ef6756d723f7cb1c113976aa4a5` |
| D2, compact layout | `f5dad975938bb3b90fdb67abc559c897b3d264446c36f6d7eb14fb2ee40eb070` | `126b8f06bb981948914d5e745f3c5867323a6fdd09e714408d31a2242a7722f0` |
| R1, release | `cff022502b1bda3469b11a0457bfb5e5632cb67aceecf86437f69f16da119371` | `b2e03fd3ac59f54b0760e4926a6e453b3cf65a0aa3444c50c89cfc591e5a803a` |

D0–D2 identify working drafts. R1 is the first tagged release. The
checks below refer to [the numbered inventory](VERIFICATION.md).

## Author findings and resolutions

**BT-F1 · Exactly five pieces and explicitness.** The count and
dependence on choices were raised as questions. D0 already gave the
five sets and two identities. Checked the availability of nonempty
witnesses for every piece, the membership of the reserved point and
the countable shift in R1. BT-02, BT-03 and BT-07 through BT-10 give
a single definition from the input, including the possible fractional
part limit 1. “Explicit” concerns definability. It carries no assertion
of a terminating ultrafilter query algorithm. Closed by verification
and the scope statement in PROJECT.md.

**BT-F2 · Convention for the two targets.** D0 correctly used labelled
copies and separated them by a translation of length 3. That distance
alone would not exclude a disconnected piece meeting both copies in
an unlabelled interpretation. D1 and later versions specify one target
per piece and give a placement at distance 5. BT-11 through BT-14
recheck the lower bound and its use in the abstract and Theorem 1.
The labelled statement is unchanged. Closed by clarification.

**BT-F3 · Equivariance for positive quadratic form.** D0 used a
continuous path of boosts to keep the determinant positive. Along that
path the two solutions for a spacelike vector stay distinct, so this
was a valid earlier argument. D1 replaced the path by an exact determinant
identity. D2 shortened the typesetting. R1 retains the algebraic proof,
with both coefficients checked separately in BT-06. Rechecked its use
at BT-07, the cap boundary in BT-08 and the final partition at BT-09
and BT-10. Closed by direct computation in the proof.

**BT-F4 · Historical scope and sources.** Verified the statements in
the journal scans and the second edition of the book. The original
discussion distinguishes an ultrafilter extension principle from
existence of a single free ultrafilter. R1 explicitly locates this
latter question in the replies. Checked S-BT, S-R, S-TW and S-K against
§1 and §4. All mathematical steps needed from the hemisphere argument
appear in R1 and BT-11 through BT-13. Closed.

**BT-F5 · Pagination and reproduction.** D1 spilled the end of §3 to a
fifth page and a second pass still requested refreshed labels. D2
restored four pages. R1 refines the opening attribution and specifies
three passes. The last pass resolves the internal references. Rendered
R1 and reviewed its four pages, with pages 2–4 pixel-identical to the
inspected D2 renderings. A second clean build reproduced R1. See
[BT-C1 through BT-C3](RELEASE.md). Closed.

**BT-F6 · Final review.** Rechecked R1 from the stated hypothesis
through the announced conclusions, including the unchanged consumers
of BT-F2 and BT-F3. No mathematical, source or essential computation
check is pending in this scope. This is the author's resolution.

**BT-F7 · Integration.** A new upstream commit established repository-wide
checkout attributes during preparation. The first atomic upload was
rejected before any ref changed. The release now occupies its own
project directory and retains the upstream attributes. Rechecked local
links, the project manifest and clean build after this change. R1 TeX
and PDF bytes did not change. Closed.
