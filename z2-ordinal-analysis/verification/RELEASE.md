# Release 1.0.0 · 12 December 2026

**Protocol_A tracked author verification** under [edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md), 13 November 2026. This is an AI-generated mathematical research manuscript for expert review.

## R01 · Release identity

[Tag z2-ordinal-analysis-v1.0.0](https://github.com/elliotglazer/astra-6-3-math/tree/z2-ordinal-analysis-v1.0.0/z2-ordinal-analysis) in `elliotglazer/astra-6-3-math`. The entire release is under `z2-ordinal-analysis/`. The version is independent of the numbering of any other project in the repository. This is the first tagged release of this manuscript.

| Object | SHA-256 |
| --- | --- |
| [Standalone TeX](../manuscript/Z2.tex), H15 | `8816ac47e09a469ebefdb2057fdf6816b651f61d7be24f0d093944e06e931404` |
| [100-page PDF](../manuscript/Z2.pdf) | `4123309c7d2f30fcb5143ffe0ee7bf118ccc370e971e0ddac7404d908b9d4eb6` |

The [manifest](../SHA256SUMS) gives the raw digest of every released file other than itself. The tag binds the manifest. The former drafts identified in [F01–F19](FINDINGS.md) are evidence of the evolution of the claims. Their checks are not attributed to the released version.

## R02 · Review scope and result

The [project brief](../PROJECT.md) fixes the target. The [claim and application inventory](CLAIMS.md) records C01–C51. The [source register](SOURCES.md) records S01–S09. The [computation guide](COMPUTATIONS.md) records E01–E06. The final assessment and the dispositions of objections are the author's own. Earlier readers and AI reviews raised questions about previous versions, as specified in the findings. No separate reviewer is represented as endorsing this release.

The author checked the assembled argument, including the following dependencies and their consumers.

* C01–C15 include the graph-to-matrix identification, both ordinal bounds, finite proof checking, uniform descent in primitive recursive arithmetic, relative consistency, conservation, clocks and reflection. The check distinguishes proof of the universal numerical implication from its application using well-foundedness.
* C16–C28 include the two lower colors, the simultaneous tree witnesses, Appendix A, the fragment translation, the top-row allocations and the uniform proof functions at fixed n. In particular the interpretation of the choice axioms is used at the level of derivations for the proof functions. A conservation statement for closed conclusions alone would not justify that use.
* C29–C34 separate finite elimination, local cut reductions, contextual descent after translation, numerical and branching observers, and cut-free arithmetic output. The local calculus retains induction and comprehension. The strong normalization assertion is relative to the specified contractions. The lower rank comparison for the infinitary reader uses its precise axioms.
* C35–C48 use the two categories, complete and partial finite supports, simultaneous choices, proof exclusion, and evaluation. These give natural embeddings in both directions. They do not identify all functors pointwise by their order types. The sharper one-level comparison on all good inputs has the range r ≤ 3. The signed constructions trade decidable identification of live roots against computability of the embedding.
* C49–C51 check Appendix B independently, the correspondence of §31 to the actual statements returned by Lean, and the support for the title, abstract and introductory theorems. Following the last substantive changes, the check revisited the two finite cycles, the closed applications of translated proofs, the zero, first and positive widths, and the hypotheses of the comparison with a proof-indexed sum. The TeX and PDF in R01 include the repairs.

The author found a supporting argument for every announced result within the stated scope and no outstanding required mathematical or source check. All external comparisons which could not be verified against the final publication are identified in S01–S09. None is invoked as an unproved theorem for the paper's conclusions. In particular there are direct arguments for the change of presentation, the strong choice interpretation and the higher evaluation formula. The supplementary ordinal adapters explicitly import the pinned developments described in S02 and E03. The paper does not appeal to those adapters to prove its two inequalities.

This judgment is fallible. There is no independent peer review of this version. The formal work does not verify the whole article. The most substantial informal checks concern the internal strength of the constructions at fixed n, the uniform syntactic translations, the interpretation of contextual reductions and the inductive representation and comparison at higher types. Appendix B concerns a specific finite-function relation in version 4 of the cited work. It does not demonstrate a cycle among collapse terms.

## R03 · Reproduction

[Builds and evidence](COMPUTATIONS.md) give tool versions, commands and the precise evidence consumed in §31. A clean dependency build compiled 455 upstream project modules. For the release evidence the standalone and ordinal builds compiled 195 and 73 modules respectively. The latter reuses 68 source files with the other toolchain. The two generated aggregate modules requested 125 and 12 statements with axiom reports. Both fresh kernel replays returned zero with empty output. A second pair of local builds into empty directories used `--compare` for the replay and the same clean upstream build. All eight generated report files matched the archived bytes. The five executable examples are identified in E02.

Run in the release directory with Python 3.12 and, for the second command, a suitable pdfLaTeX installation and Poppler.

```sh
python -B verification/check.py --negative
python -B verification/check.py --negative --rebuild
```

E06 records the diagnostic and raster comparison, including the hash of the 100 page digests. The checker also tests the local record links and the source line targets in the reading guide. The archived transcripts can be checked without any Lean installation. For new proof checking run E01–E05. Successful build and replay do not decide the correctness of the paper arguments or the adequacy of their formal counterparts.

## R04 · Effort record

This pass used one active authoring agent. The following intervals on 12 December 2026 use UTC. Each line assigns wall time to the main activity in that interval. Compilations overlapped the mathematics and are not counted again as agent time. A phase boundary recorded only to the minute is represented at the beginning of that minute.

| Main activity | UTC interval | Elapsed seconds | Agent-hours |
| --- | --- | ---: | ---: |
| Mathematics, source comparison and repairs | 10:23:05–10:47:00 | 1,435 | 0.399 |
| Review of the proof and applications | 10:47:00–11:11:58 | 1,498 | 0.416 |
| Release preparation and reproducibility tooling | 11:11:58–11:36:06 | 1,448 | 0.402 |
| Mathematics, second pass and repairs | 11:36:06–11:50:18 | 852 | 0.237 |
| Review of the announcements | 11:50:18–11:52:40 | 142 | 0.039 |
| Release evidence, comparison runs and final checks | 11:52:40–12:10:11 | 1,051 | 0.292 |
| **Measured total** | **10:23:05–12:10:11** | **6,426** | **1.785** |

The interval ends at the reproducibility check. Earlier research, final packaging and remote verification are outside this measurement. No reliable token meter for this pass or its individual phases was available. No token estimate is substituted.
