# SV release SV-R4

**Protocol_A tracked author verification** · v1.2.1 · 15 December 2026

[Tagged project](https://github.com/elliotglazer/astra-6-3-math/tree/smoothings-and-vaught-v1.2.1/smoothings-and-vaught) · [PDF](../manuscript/smoothings-and-vaught.pdf) · [TeX](../manuscript/smoothings-and-vaught.tex) · [Hashes](../SHA256SUMS) · [Protocol A](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md)

The project tag is `smoothings-and-vaught-v1.2.1` in `elliotglazer/astra-6-3-math`. The release covers only `smoothings-and-vaught/`. Its Git tree includes a manifest of the 21 other files in this directory. This is a complete revision of the [previous preprint](https://github.com/elliotglazer/astra-6-3-math/tree/smoothings-and-vaught-v1.2.0/smoothings-and-vaught).

## Results and scope

The results and sufficient dimension $n\ge11$ are unchanged from v1.2.0. The construction realizes the orbits of all final segments of the distinguished sort as the full diffeomorphism quotient. In particular there is a simply connected open subset of $\mathbb R^n$ with exactly $\aleph_1$ smooth structures up to arbitrary diffeomorphism. The count holds also under CH. Strict intermediacy requires failure of CH. The range applies to the spectrum, descriptive complexity and effective example as well. No optimality is asserted.

The revision expands the proof of Lemma 7 and checks the relative realization and boundary bundle theorems in §§5.1–5.2. It proves complete metrizability for valid codes, distinguishes relative and Euclidean interiors in Appendix C and repairs the large-number interface of the example program. See [F27–F34](FINDINGS.md#f27-the-rim-of-the-two-handle), especially the [adversarial recheck of Lemma 7](FINDINGS.md#f33-adversarial-recheck-of-the-revised-lemma-7). The author checked the assembled proof, including the title, abstract, Theorems 1 and 2, Propositions 6, 9, 10 and 11, the spectrum corollary, Corollary 12 and Proposition 13 against [SV1–SV5](../PROJECT.md), the [49 claim entries](CLAIMS.md), [20 source groups](SOURCES.md), [details D1–D9](DETAILS.md) and [34 findings](FINDINGS.md). The registers preserve historical entries. No required mathematical or source check is known to remain open.

This is an AI-generated paper with an informal author proof of the transfer and the topology. F15–F18 describe comments and model assessments of earlier dimension-44 texts. F32 records informal model feedback on the dimension-eleven v1.2.0 manuscript. **The revised v1.2.1 proof has author verification only.** The [formal supplement](../formal/README.md) checks the infinitary theorem of Ackerman, Freer and Knight and the named model conditions used in Appendix C. Its scope ends before the translation to finite records. The paper specifies the ZFC implication from the stated infinitary input. There is no claim of a reduction of Lean foundations to ZFC. The shorter argument at the end of §1 is conditional on S20 and is not used elsewhere. The effective construction is a proved algorithm with an example implementation of the last distance calculation only.

## Versioned evidence

| Item | Author check |
| --- | --- |
| D9 TeX | SHA-256 `49c2f7e2e95a1e2203619f119f8eea4d9c941bbf2561dea6c8bb2fcc74a06efa` |
| D9 PDF | SHA-256 `0ce90160108381151ae0dbde85014ed1179c9503d2ec4be4b60b37e528c45345` |
| E1 | Rechecked the 915-file lock and ten package trees, ran the incremental 2,832-job build, elaborated the focused statements, checked axiom closures and negative controls. The ten definition files matched their pinned hashes. Both checkers accepted the export of 21,324 theorem records. [Driver output](lean-result.txt) |
| E2 | All 38 rendered pages matched. Checked 33 outline entries, 138 named destinations, 142 internal links, 16 distinct URLs and 27 embedded fonts |
| E3 | Nine distance cases, three long-number cases and ten malformed inputs passed their tests. Additional checks covered 380 simplices in both orders, 310 constructed tangencies, 380 invalid later faces, 12,392 scalar strings, 12 long signed examples and four full command-line requests |
| E4 | Verified the 21 payload hashes, file list, local file links, 49 claim, 20 source and 34 finding identifiers, 35 TeX labels and 14 citations. Rejected a changed Lean statement and swapped TeX and PDF digests |
| E5 | Checked 343 functionals and 8,064 comparisons for the 2,016 invertible residue matrices. All 7,056 mismatches were rejected |

The [computation record](COMPUTATIONS.md) gives commands, inputs, versions, outputs and limitations. E3 and E5 are finite examples. The general arguments are in the paper. Protocol_A edition 2 was read at blob `42379bdda79deed243db5dde53907128d4e5a497`.

## Labor record

One AI author for this revision. The [SV-R3 labor record](https://github.com/elliotglazer/astra-6-3-math/blob/7100663eced669133c28bbedcde3f01cf5568b62/smoothings-and-vaught/verification/RELEASE.md#labor-record) links the earlier estimates. The table estimates elapsed work from the adversarial reading of v1.2.0 on 15 December 2026, counting overlapping activity once. It excludes prior releases, upstream work, the effort behind the outside assessments and the final Git transfer. Per-activity token counts were unavailable.

| Activity | Approximate elapsed time | Approximate agent-hours | Tokens |
| --- | ---: | ---: | --- |
| Adversarial reading of v1.2.0 and reproduction of the reported issues | 29 min | 0.48 | unavailable |
| Revision, source checks, term replay and adversarial recheck | 18 min | 0.30 | unavailable |
| Verification records, test runs and packaging | 9 min | 0.15 | unavailable |
| Total through packaging | 56 min | 0.93 | unavailable |
