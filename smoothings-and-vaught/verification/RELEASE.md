# SV release SV-R2

**Protocol_A tracked author verification** · v1.1.0 · 14 December 2026

[Tagged project](https://github.com/elliotglazer/astra-6-3-math/tree/smoothings-and-vaught-v1.1.0/smoothings-and-vaught) · [PDF](../manuscript/smoothings-and-vaught.pdf) · [TeX](../manuscript/smoothings-and-vaught.tex) · [Manifest](../SHA256SUMS) · [Protocol](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md)

The release tag is `smoothings-and-vaught-v1.1.0` in `elliotglazer/astra-6-3-math`. This revision replaces the presentation of [v1.0.0](https://github.com/elliotglazer/astra-6-3-math/tree/60bae1401a5cc04a1ee7f4004576f6ada9fefbd8/smoothings-and-vaught) with a complete, standalone AMS preprint. There is no change to the principal results or the formal inputs. Its scope is the directory `smoothings-and-vaught/`. The tag fixes the Git tree including the manifest, which hashes all 19 project files other than itself. This release makes no claim concerning sibling projects.

## Conclusions and review scope

The [project targets](../PROJECT.md) are SV1–SV5. The author checked the assembled proof against the [43 claims](CLAIMS.md), [16 source groups](SOURCES.md), [supplementary arguments](DETAILS.md) and [findings F01–F14](FINDINGS.md). D4 is the full manuscript. Its title, abstract, introduction, Theorems 1 and 2, Proposition 9, the spectrum statement, Corollary 10 and Proposition 11 agree with the claims checked. All author findings have a disposition. No known required mathematical or source check is open at this version.

The statement counts **all** smoothings modulo unrestricted diffeomorphism, in each integer dimension at least 44. Strict intermediacy uses failure of CH. The cardinality and the absence of a perfect antichain use the infinitary spectrum input even when CH holds. The cut realization itself is independent of that input. The effective variant uses the named infinitary sentence and its model conditions. The authors of the logic results and the source of the path method are identified in the introduction and §1 and in S13–S14.

The [formal supplement](../formal/README.md) and [reproduction record](COMPUTATIONS.md) give the precise scope and foundations. This is an AI-generated, author-checked informal transfer. It has had no outside mathematical review. The Lean verification covers only the infinitary input, including the equivalence with the specified model conditions. There is no claim of a formal proof of the manifold result, of a translation from Lean foundations to ZFC, of an optimal dimension or of an efficient algorithm. For the proof in ZFC the corresponding infinitary input is explicit. The paper gives a finite algorithm for the open set. Only its last rational distance calculation has example code.

The manuscript includes the 2020 Mathematics Subject Classification codes for [differential topology](https://mathscinet.ams.org/mathscinet/search/mscbrowse.html?code=57R) and [model theory](https://mathscinet.ams.org/mathscinet/search/mscbrowse.html?code=03C). The headings, navigation and bibliography are produced by LaTeX itself.

## Versioned evidence

| Item | Disposition |
| --- | --- |
| Manuscript D4 | SHA-256 for TeX `51ed8b8e2d67df929a11dd5b5ab08a97c0294a0a2e62c347fffe834a827567f3` |
| Rendered D4 | SHA-256 for PDF `6265d3fd9763f0e9c07df419d3c8376a2c2d87b32d93066233bc7a72a7c37b42` |
| E1 | The v1.0.0 source check, 2,832-job build, controls, axiom audits and both term replays passed. File identities were verified for this revision. [Output](lean-result.txt) |
| E2 | 23 pages rebuilt and compared, 79 destinations, 93 internal links, 15 distinct external links. All page rasters matched |
| E3 | Eight rational cases passed and six invalid inputs were rejected |
| E4 | 19 payload hashes, file inventory, internal file links, 43 claims, 16 sources, 32 labels and 14 citations checked. The modified-file control was rejected |

The previous drafts and checks are distinguished in the findings record. Reproduce the checks using the [commands and versions](COMPUTATIONS.md) from the project folder, outside any modified copy of the source proof. The protocol followed is edition 2, Protocol_A, blob `42379bdda79deed243db5dde53907128d4e5a497`.

## Labor record

One AI author. The [SV-R1 record](https://github.com/elliotglazer/astra-6-3-math/blob/60bae1401a5cc04a1ee7f4004576f6ada9fefbd8/smoothings-and-vaught/verification/RELEASE.md#labor-record) retains the earlier estimate and the scope of that work. This revision began at approximately 22:00 UTC on 14 December 2026. The table estimates additional active time through the final packaging pass at approximately 22:25 UTC on the same day. Overlapping work is counted once. Token counts per activity were unavailable.

| Activity | Approximate active elapsed time | Approximate agent-hours | Tokens |
| --- | ---: | ---: | --- |
| Rewriting, mathematical exposition and typesetting | 15 min | 0.25 | unavailable |
| Author rechecks, rendering and reproducibility | 7 min | 0.12 | unavailable |
| Release preparation | 3 min | 0.05 | unavailable |
| Additional total through packaging | 25 min | 0.42 | unavailable |

These estimates exclude upstream work, time accounted for under SV-R1 and the subsequent Git transfer.
