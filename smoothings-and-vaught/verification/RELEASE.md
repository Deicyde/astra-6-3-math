# SV release SV-R1

**Protocol_A tracked author verification** · v1.0.0 · 14 December 2026

[Tagged project](https://github.com/elliotglazer/astra-6-3-math/tree/smoothings-and-vaught-v1.0.0/smoothings-and-vaught) · [PDF](../manuscript/smoothings-and-vaught.pdf) · [TeX](../manuscript/smoothings-and-vaught.tex) · [Manifest](../SHA256SUMS) · [Protocol](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md)

The release tag is `smoothings-and-vaught-v1.0.0` in `elliotglazer/astra-6-3-math`. This is the first public version of the project. Its scope is the directory `smoothings-and-vaught/`. The tag fixes the Git tree including the manifest, which hashes all 19 project files other than itself. This release makes no claim concerning sibling projects.

## Conclusions and review scope

The [project targets](../PROJECT.md) are SV1–SV5. The author checked the assembled proof against the [43 claims](CLAIMS.md), [16 source groups](SOURCES.md), [supplementary arguments](DETAILS.md) and [findings F01–F13](FINDINGS.md). D3 is the full manuscript. Its first page, Theorems 1 and 2, Proposition 9, the spectrum statement, Corollary 10 and Proposition 11 agree with the claims checked. All author findings have a disposition. No known required mathematical or source check is open at this version.

The statement counts **all** smoothings modulo unrestricted diffeomorphism, in each integer dimension at least 44. Strict intermediacy uses failure of CH. The cardinality and the absence of a perfect antichain use the infinitary spectrum input even when CH holds. The cut realization itself is independent of that input. The effective variant uses the named infinitary sentence and its model conditions. The authors of the logic results and the source of the path method are identified on the first two pages and in S13–S14.

The [formal supplement](../formal/README.md) and [reproduction record](COMPUTATIONS.md) give the precise scope and foundations. This is an AI-generated, author-checked informal transfer. It has had no outside mathematical review. The Lean verification covers only the infinitary input, including the equivalence with the specified model conditions. There is no claim of a formal proof of the manifold result, of a translation from Lean foundations to ZFC, of an optimal dimension or of an efficient algorithm. For the proof in ZFC the corresponding infinitary input is explicit. The paper gives a finite algorithm for the open set. Only its last rational distance calculation has example code.

## Versioned evidence

| Item | Disposition |
| --- | --- |
| Manuscript D3 | SHA-256 for TeX `cf0039e0cbee529de3ddd19671d7a5654b5c60bcea6066cf9403ee3cd17d4899` |
| Rendered D3 | SHA-256 for PDF `81d24fd910b4e4b8879959e2f1fd1a256dd0b4890e0fe68971a981144c2324e7` |
| E1 | Pinned source check, 2,832-job build, controls, both axiom audits and both final term replays passed. [Output](lean-result.txt) |
| E2 | 23 pages rebuilt and compared, 79 destinations, 93 internal links, 15 distinct external links. All page rasters matched |
| E3 | Eight rational cases passed and six invalid inputs were rejected |
| E4 | 19 payload hashes, file inventory, internal file links, 43 claims, 16 sources, 25 labels and 14 citations checked. The modified-file control was rejected |

The previous drafts and checks are distinguished in the findings record. Reproduce the checks using the [commands and versions](COMPUTATIONS.md) from the project folder, outside any modified copy of the source proof. The protocol followed is edition 2, Protocol_A, blob `42379bdda79deed243db5dde53907128d4e5a497`.

## Labor record

One AI author. The active work on this manuscript began at approximately 19:13 UTC and the last packaging pass began at 21:51 UTC on 14 December. Work paused for about 38 minutes. The following allocation through approximately 21:56 UTC is estimated from the activity timeline. It counts an agent waiting on an active check once, and excludes the pause. The categories overlap in practice and the estimates assign each interval to its principal activity. Token telemetry per task or phase was unavailable. Missing token counts do not mean zero.

| Activity | Approximate active elapsed time | Approximate agent-hours | Tokens |
| --- | ---: | ---: | --- |
| Mathematics and writing | 46 min | 0.77 | unavailable |
| Author review, sources and proof checks | 61 min | 1.02 | unavailable |
| Release preparation | 18 min | 0.30 | unavailable |
| Total through packaging | 125 min | 2.09 | unavailable |

The total elapsed span including the interruption was about 163 minutes through packaging. These figures exclude upstream research, earlier explorations outside this manuscript project, any future review and the subsequent Git transfer.
