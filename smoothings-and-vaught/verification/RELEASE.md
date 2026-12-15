# SV release SV-R5

**Protocol_A tracked author verification** · v1.3.0 · 15 December 2026

[Tagged project](https://github.com/elliotglazer/astra-6-3-math/tree/smoothings-and-vaught-v1.3.0/smoothings-and-vaught) · [PDF](../manuscript/smoothings-and-vaught.pdf) · [TeX](../manuscript/smoothings-and-vaught.tex) · [Hashes](../SHA256SUMS) · [Protocol A](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md)

The project tag is `smoothings-and-vaught-v1.3.0` in `elliotglazer/astra-6-3-math`. The release covers only `smoothings-and-vaught/`. Its Git tree includes a manifest of the 21 other files in this directory. This is a complete revision of the [previous preprint](https://github.com/elliotglazer/astra-6-3-math/tree/smoothings-and-vaught-v1.2.1/smoothings-and-vaught).

## Results and scope

The main count and sufficient dimension $n\ge11$ are unchanged from v1.2.1. The construction realizes the orbits of all final segments of the distinguished sort as the full diffeomorphism quotient. In particular there is a simply connected open subset of $\mathbb R^n$ with exactly $\aleph_1$ smooth structures up to arbitrary diffeomorphism. The count holds also under CH. Strict intermediacy requires failure of CH. The range applies to the spectrum, descriptive complexity and effective example as well. No optimality is asserted.

The introductory thinness corollary and Appendix B distinguish two manifolds with the same number of smoothings under CH. For the main example every real-valued Borel invariant has countable image and every Borel law on codes concentrates on countably many types. Partial transversals are universally null and perfectly meager. For the comparison manifold a Cantor set of inequivalent codes carries a law annihilating every type. C50–C56 and D10 record the checks.

C57–C61 and D11 give a lower bound of five for uncountable thin quotients on simply connected Euclidean open sets. The dimension-four argument uses the compact embedding hypothesis of Gompf’s lemma, which is automatic for a Euclidean open subset with its usual smoothing. A separate obstruction requires dimension at least ten for the seventh homology of this example. The proof makes no general exclusion in dimensions five through ten or for all noncompact four-manifolds. The counting convention is ZFC, including the countable choice step in §7.

This is an AI-generated paper with an informal author proof of the transfer and the topology. F15–F18 describe comments and model assessments of earlier dimension-44 texts. F32 records informal model feedback on the dimension-eleven v1.2.0 manuscript. F35 records a comparison concerning the same earlier issue. **The v1.3.0 revision has author verification only.** The [formal supplement](../formal/README.md) checks the infinitary theorem of Ackerman, Freer and Knight and the named model conditions used in Appendix C. Its scope ends before the translation to finite records. The paper specifies the ZFC implication from the stated infinitary input. There is no claim of a reduction of Lean foundations to ZFC. The shorter argument at the end of §1 is conditional on S20 and is not used elsewhere. The effective construction is a proved algorithm with an example implementation of the last distance calculation only.

## Versioned evidence

| Item | Author check |
| --- | --- |
| D10 TeX | SHA-256 `11f16969bff324ceb48a57f608f21affb593408627fadf48d7f962dfe35f1b98` |
| D10 PDF | SHA-256 `7d27391b9bb0cb7d6e1acdeead4513ee3333e2d980b1a48776eea4faf7a5b33c` |
| E1 | Rechecked the 915-file lock and ten package trees, ran the incremental 2,832-job build, elaborated the focused statements, checked axiom closures and negative controls. The ten definition files matched their pinned hashes. Both checkers accepted the export of 21,324 theorem records. [Driver output](lean-result.txt) |
| E2 | All 43 rendered pages matched. Checked 36 outline entries, 163 named destinations, 170 internal links, 22 distinct URLs and 27 embedded fonts. Inspected the page layouts and the new passages in detail |
| E3 | Nine distance cases, three long-number cases and ten malformed inputs passed their tests. Additional checks covered 380 simplices in both orders, 310 constructed tangencies, 380 invalid later faces, 12,392 scalar strings, 12 long signed examples and four full command-line requests |
| E4 | Verified the 21 payload hashes, file list, local file links, 61 claim, 25 source and 40 finding identifiers, 35 TeX labels and 20 citations. Rejected a changed Lean statement and swapped TeX and PDF digests |
| E5 | Checked 343 functionals and 8,064 comparisons for the 2,016 invertible residue matrices. All 7,056 mismatches were rejected |

The [computation record](COMPUTATIONS.md) gives commands, inputs, versions, outputs and limitations. E3 and E5 are finite examples. The general arguments are in the paper. Protocol_A edition 2 was read at blob `42379bdda79deed243db5dde53907128d4e5a497`.

## Labor record

One AI author for this revision. The [SV-R4 labor record](https://github.com/elliotglazer/astra-6-3-math/blob/28489a83997bc24d130992b87a2d6210a9f36432/smoothings-and-vaught/verification/RELEASE.md#labor-record) links the earlier estimates. Approximate elapsed time on 15 December 2026 includes related source searches and discussion during the revision. Overlapping activities count once. This excludes prior releases, upstream work, external assessments and the final Git transfer. Token counts are unavailable.

| Activity | Approximate elapsed time | Approximate agent-hours | Tokens |
| --- | ---: | ---: | --- |
| Thinness arguments, source checks and initial term replay | 12 min | 0.20 | unavailable |
| Dimension bounds, foundation checks, typesetting and recheck | 13 min | 0.22 | unavailable |
| Verification records, controls and packaging | 6 min | 0.10 | unavailable |
| Total through packaging | 31 min | 0.52 | unavailable |
