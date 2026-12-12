# Research release

## R01 · Identification

**Forceable $V=\mathrm{HOD}$ and the order of grounds** · 12 December 2026 · v1.0.0

Repository [elliotglazer/astra-6-3-math](https://github.com/elliotglazer/astra-6-3-math), directory `forceable-hod/`, tag [`forceable-hod-v1.0.0`](https://github.com/elliotglazer/astra-6-3-math/tree/forceable-hod-v1.0.0/forceable-hod). First research release of this work. The tag identifies a complete snapshot. [SHA256SUMS](../SHA256SUMS) records the SHA-256 digest of each file in the directory except the manifest itself. The tagged commit binds the manifest.

| Manuscript | Bytes | SHA-256 |
| --- | ---: | --- |
| [Standalone TeX](../manuscript/forceable-hod.tex) | 179473 | `b1ebfb75fa7060e67f6a5145fe84cdd0bb5b86aeaae3062a2ab2294da639a1e8` |
| [PDF, 45 pages](../manuscript/forceable-hod.pdf) | 711283 | `97e5f1bef07585f56e5c167b118307931ef1cef41384fd1c0e12e7cd8efc3bee` |

## R02 · Scope and disposition

**Protocol_A tracked author verification** under [edition 2, 13 November 2026](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md). The protocol file at the referenced commit has Git blob ID `42379bdda79deed243db5dde53907128d4e5a497`.

The [project scope](../PROJECT.md) gives T1–T4. The author checked the assembled research draft, including the title, abstract, statements of Theorems A and B, proofs, corollaries and all three appendices. [C01–C49](CLAIMS.md) identify the supporting lines, assumptions, source applications and consumers. In particular C40–C41 address the relative consistency claim, C42 deals with generic HOD, C43–C45 address exact iteration, C46 gives the sharp bounds, C47–C48 check two restrictions on limit forcing, and C49 relates the conclusions to the original question.

The [source register](SOURCES.md) identifies the published theorem inputs, the scope of the historical comparisons and the elementary arguments used to connect them. The release includes [A1–A6](ARGUMENTS.md). These proofs are part of the verification of the cited preprint applications. The manuscript is unchanged from D3. It is self-contained as a TeX build. Read the supplement with it for the mathematical source checks.

## R03 · Review history and limits

The [findings and changes](FINDINGS.md) record F01–F22 and preserve the scopes and verdicts of the earlier reports. The review distinguished a failure of the first-controlled-occurrence rule under lapsing control from a counterexample to the theorem. D3 assumes increasing control intervals, decides the associated control and selection data, and separates universal legality from forced success. The author rechecked the uses in the auxiliary sequence, the limit of selected tops, distributivity and the stopping argument, as well as their consumers in the assembled paper.

This is an AI-generated proposed solution. Earlier same-family AI reviews, including a fresh reading of D2 concentrated on Sections 3–7, are additional internal evidence. The closing review of D3 and the supplementary proofs is by the author alone. The author found no outstanding required source check or unresolved mathematical premise beyond the stated hypotheses. The relative consistency argument of §10.4 is a finite-fragment argument in ordinary mathematical prose. No outside expert review, cross-family audit, formal verification or guarantee of correctness is claimed.

## R04 · Reproduction

There are **no essential computations in the mathematical proof**. No numerical output, experimental search, oracle or computer certificate is used to infer a universal assertion. The following are reproducibility checks on the release itself.

From the checked-out `forceable-hod/` directory, with Python 3.10 or newer, run

```sh
python verification/check.py --negative-test
python verification/check.py --negative-test --rebuild
```

The [program](check.py) has SHA-256 `faeda58d97c54b09b9001cc9f066ee4161001724abd306f7814f9f1841291ce9`. It uses the Python standard library. The optional build needs `pdflatex` and `pdftoppm` on the search path. The tested environment used Python 3.12.14, MiKTeX 25.3 with pdfTeX 1.40.27, and Poppler 26.11.0. Required LaTeX packages are in the preamble of the standalone source. It uses `amsart`, Latin Modern, microtype and hyperref, with a bibliography in the file. There are no external images or chapter files.

The program checks the complete file set, digests, release identifiers, local file links, labels, citations, claim ranges, dependency order and reverse consumer lists. It runs negative tests on temporary copies. One appends a byte to the TeX. The other supplies a forward dependency to C01 and calls the inventory checker directly, so a checksum failure cannot mask the graph test. For the build it copies only the TeX into a temporary directory and runs pdfLaTeX twice with `-no-shell-escape -interaction=nonstopmode -halt-on-error`, also disabling automatic installation on MiKTeX. It uses `pdftoppm -scale-to 1200` to render both PDFs, then compares SHA-256 values of the complete PPMs page by page. The comparison allows metadata and PDF identifiers to differ. Font or package changes can affect layout.

## R05 · Observed output

The second command above gave

```text
Python 3.12.14
Package: 11 checksums and local file links OK
TeX: 3768 lines, 83 labels, 213 references, 23 citations, 8 bibliography entries
Inventory: 49 claims, 200 claim edges, 59 source ranges, 18 source entries, 6 supplements, 22 findings
Negative tests: changed TeX and a forward dependency both rejected
MiKTeX-pdfTeX 4.21 (MiKTeX 25.3)
pdftoppm version 26.11.0
pdfLaTeX: two passes, 2 underfull boxes, font expansion warnings: 1
Render: 45/45 identical PPM pages at 1200 pixels on the long side
Artifact checks passed
```

The two underfull vertical boxes and the pdfTeX font expansion warning also occur in the original build. No overfull box, missing character, unresolved citation or undefined reference appeared on the second pass. All page comparisons passed. The patterns in the checker recognize this paper's syntax. They do not parse arbitrary LaTeX or assess the substance of the mathematical arguments.

## R06 · Labor record

One authoring agent performed this Protocol A pass. These UTC observations on 12 December 2026 run through the second reproduction check at 11:14:12. Each interval is assigned to its principal activity. Agent-hours are elapsed seconds for this one agent divided by 3600, rounded to three decimals.

| Activity | UTC intervals | Elapsed | Agent-hours | Tokens |
| --- | --- | ---: | ---: | --- |
| Mathematics, supplementary proofs | 10:53:05–10:54:40 | 95 s | 0.026 | Unavailable |
| Review, source checks, claim inventory and findings | 10:45:46–10:52:27 and 10:54:40–11:10:55 | 1376 s | 0.382 | Unavailable |
| Release setup, scope and reproduction | 10:44:40–10:45:46, 10:52:27–10:53:05 and 11:10:55–11:14:12 | 301 s | 0.084 | Unavailable |
| Measured total | 10:44:40–11:14:12 | 1772 s | 0.492 | Unavailable |

No token counter for this pass or reliable breakdown of the earlier research and reviews was available. These observations exclude that earlier work and the final release record, packaging, upload and remote verification after the cutoff. Missing quantities have not been estimated.
