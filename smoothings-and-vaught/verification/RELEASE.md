# SV release SV-R3

**Protocol_A tracked author verification** · v1.2.0 · 15 December 2026

[Tagged project](https://github.com/elliotglazer/astra-6-3-math/tree/smoothings-and-vaught-v1.2.0/smoothings-and-vaught) · [PDF](../manuscript/smoothings-and-vaught.pdf) · [TeX](../manuscript/smoothings-and-vaught.tex) · [Hashes](../SHA256SUMS) · [Protocol A](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md)

The project tag is `smoothings-and-vaught-v1.2.0` in `elliotglazer/astra-6-3-math`. The release covers only `smoothings-and-vaught/`. Its Git tree includes a manifest of the 20 other files in this directory. This is a complete revision of the [previous preprint](https://github.com/elliotglazer/astra-6-3-math/tree/smoothings-and-vaught-v1.1.0/smoothings-and-vaught).

## Results and scope

The construction now works for every integer $n\ge 11$, lowering the earlier sufficient dimension by 33. It realizes the orbits of all final segments of the distinguished sort as the full diffeomorphism quotient. In particular there is a simply connected open subset of $\mathbb R^n$ with exactly $\aleph_1$ smooth structures up to arbitrary diffeomorphism. The count holds also under CH. Strict intermediacy requires failure of CH. The range applies to the spectrum, descriptive complexity and effective example as well. No optimality is asserted.

The new proof uses a six-dimensional handlebody times a five-sphere, a separate four-dimensional spine recording the order, a relative realization argument and a calculation of marked smoothings. The author checked the assembled proof, including the title, abstract, Theorems 1 and 2, Propositions 6, 9, 10 and 11, the spectrum corollary, Corollary 12 and Proposition 13, against [SV1–SV5](../PROJECT.md), the [49 claim entries](CLAIMS.md), [20 source groups](SOURCES.md), [details D1–D9](DETAILS.md) and [findings F01–F26](FINDINGS.md). These counts retain historical entries. The historical PDF summary discrepancy is corrected in F16. No required mathematical or source check is known to remain open.

This is an AI-generated paper with an informal author proof of the transfer and the topology. F15–F18 describe comments and model assessments of earlier dimension-44 texts. **The dimension-eleven proof has author verification only.** The [formal supplement](../formal/README.md) checks the infinitary theorem of Ackerman, Freer and Knight and the named model conditions used in Appendix C. Its scope ends before the translation to finite records. The paper specifies the ZFC implication from the stated infinitary input. There is no claim of a reduction of Lean foundations to ZFC. The shorter argument at the end of §1 is conditional on S20 and is not used elsewhere. The effective construction is a proved algorithm with an example implementation of the last distance calculation only.

## Versioned evidence

| Item | Author check |
| --- | --- |
| D8 TeX | SHA-256 `155a1ccb5b419093686626a0686561cfac5099db3590badc5c0ffdd878f367af` |
| D8 PDF | SHA-256 `3365eb55cd22c8569ff058b0e76dc6b97e6615003081e61fec0bff7b1c4ac897` |
| E1 | Rechecked the 915-file lock and ten package trees, ran the incremental 2,832-job build, elaborated the focused statements, checked axiom closures and negative controls. Both checkers accepted the export of 21,324 theorem records. [Driver output](lean-result.txt) |
| E2 | All 36 rendered pages matched. Checked 33 outline entries, 133 named destinations, 138 internal links, 15 distinct URLs and 27 embedded fonts |
| E3 | Nine exact distance tests passed, including tangency in dimension eleven. Six malformed inputs were rejected |
| E4 | Verified the 20 payload hashes, file list, local file links, 49 claim, 20 source and 26 finding identifiers, 35 TeX labels and 14 citations. Rejected a damaged copy |
| E5 | Checked 343 functionals and 8,064 comparisons for the 2,016 invertible residue matrices. All 7,056 mismatches were rejected |

The [computation record](COMPUTATIONS.md) gives commands, inputs, versions, outputs and limitations. E3 and E5 are finite examples. The general arguments are in the paper. Protocol_A edition 2 was read at blob `42379bdda79deed243db5dde53907128d4e5a497`.

## Labor record

One AI author for the current revision. The [SV-R2 record](https://github.com/elliotglazer/astra-6-3-math/blob/e87a54f3bcb4073b030dd234c3fe69af74d2fb35/smoothings-and-vaught/verification/RELEASE.md#labor-record) links the earlier estimates. The table estimates new elapsed work beginning about 17:47 UTC on 15 December 2026, with overlapping work counted once. It excludes the earlier drafts and their assessments, upstream work and the subsequent Git transfer. Token counts per activity were unavailable.

| Activity | Approximate elapsed time | Approximate agent-hours | Tokens |
| --- | ---: | ---: | --- |
| Dimension search | 30 min | 0.50 | unavailable |
| Manuscript, source checks, proof audit and term replay | 40 min | 0.67 | unavailable |
| Final record, output and packaging checks | 14 min | 0.23 | unavailable |
| Total through packaging | 84 min | 1.40 | unavailable |
