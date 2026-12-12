# Release 1.0.0

[Paper](../manuscript/evenness.pdf) · [Source](../manuscript/evenness.tex) · [Targets](../PROJECT.md) · [Claims](CLAIMS.md) · [Sources](SOURCES.md) · [Findings](FINDINGS.md) · [Manifest](../SHA256SUMS)

**L1.** 12 December 2026. [Tagged project](https://github.com/elliotglazer/astra-6-3-math/tree/evenness-v1.0.0/evenness) at `evenness-v1.0.0`, within the `evenness/` directory of `elliotglazer/astra-6-3-math`. The tag names the commit containing the complete manuscript, records and scripts. Other projects in the repository are outside this review.

**Protocol_A tracked author verification.** The applicable text is [framework edition 2, 13 November 2026](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md), Git blob `42379bdda79deed243db5dde53907128d4e5a497`.

## Review scope

The author checked the assembled argument M8 for targets T1–T4, including the title, abstract, Theorems 1.1, 6.1, 7.1 and 19.2, and Corollary 19.3. Record V1 traces the proof and the uses of the auxiliary constructions. S1 gives the common foundations and the published comparisons. R1 identifies the earlier gaps, repairs and downstream rechecks. The only premise of the relative consistency assertions is consistency of ZF. Neither a formal proof nor independent peer review is claimed for this AI-generated paper. The checks do not guarantee freedom from error.

The algebra and forcing arguments in the paper are self-contained. There is no essential computation, unchecked numerical estimate, imported certificate or software axiom. No required mathematical or source check is known to remain open after the author review.

| Release object | SHA-256 |
| --- | --- |
| M8, TeX | `a323a877061442a4ee47bd053416ad93017ac472f3d7bc19841b54337ee4588a` |
| Typeset paper, 44 pages | `5d1d715ed96fb5910821ead17c87e53febbdf296e35b4499f08be16235be7e8e` |
| C1, `scripts/identities.py` | `2f962c5892a4ab1b3d1868213ad89745b1a4400d2b60b627478aabf1e9c70c06` |
| C2, `scripts/verify.py` | `c0d54df8e93e28e407398905145c184843a3fe807a50efad8cebf412fce839f0` |

The manifest binds the twelve project files, excluding the manifest itself. The Git tag binds the manifest along with those files. Text files use UTF-8 or ASCII with LF line endings.

## C1. Supplementary exact identities

Run from the repository root using Python 3.10 or later with the standard library.

```sh
python evenness/scripts/identities.py
```

The program contains its entire input. Sparse matrix entries are finite sets of words in noncommuting letters over the field of two elements. Addition takes symmetric difference. Multiplication concatenates words along matching block indices, cancelling duplicates modulo two. The determinant calculation alone sorts commuting scalar monomials. The loops range over finite supports and the two sets of $2^6$ bit patterns.

It checks the path and swap products of §§8 and 12, the relative transformations and pulled-back units for both versions of Lemma 15.4, the block inverse, conjugations and deletion in Lemma 16.2, and the determinant in Case 2 of Lemma 17.1. One deliberate deletion of the shared-row times private-column term must leave the specific word `BP` in the indicated block. The earlier script with SHA-256 `eed36d01c6c70b0939a81b34436ab37434fa4101a11d332fa0e48e4d60f98d5d` checked the original 64 relative maps. The released version adds the dual case and both pullback tests. Output from the release input follows.

```text
Path, swap, high comparison, gluing and copy determinant passed.
High relative maps and pullbacks passed for 128 cases (2 x 64).
Rejected the deletion formula without the cross term B_shared A_private.
```

The computation checks only the specified block identities. The infinitary group argument, plan compatibility, symmetric interpretation and consistency implications rely on the manuscript proofs.

## C2. Integrity and typesetting

From the repository root, the first command checks the manifest and C1. The second also runs three pdfLaTeX passes on the release TeX in a new temporary directory and checks the last log for warnings, errors and box problems. The last command additionally requires byte equality with the distributed PDF.

```sh
python evenness/scripts/verify.py
python evenness/scripts/verify.py --build
python evenness/scripts/verify.py --require-same-pdf
```

The typesetting command in that temporary directory is `pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error evenness.tex`. The paper contains its bibliography and needs no other source files. A LaTeX installation with the packages listed in the preamble is required for the build options. Different distributions, package releases or fonts can change PDF bytes. The default integrity check applies to an unchanged release checkout.

The review environment used CPython 3.12.14 on Windows, MiKTeX 25.3, pdfTeX 3.141592653-2.6-1.40.27, LaTeX2e 2024-11-01 patch level 2 and L3 2025-01-18. The clean rebuild was byte-identical. The strict command gives the following output, including the C1 lines.

```text
SHA-256 verified for 12 files.
Path, swap, high comparison, gluing and copy determinant passed.
High relative maps and pullbacks passed for 128 cases (2 x 64).
Rejected the deletion formula without the cross term B_shared A_private.
Rebuilt PDF SHA-256 5d1d715ed96fb5910821ead17c87e53febbdf296e35b4499f08be16235be7e8e
Byte-identical with the release.
```

For the visual check, all pages were rendered with Poppler `pdftoppm` 26.11.0 using `-scale-to 850 -png`. After revisions, unchanged page images were compared by SHA-256 and all changed pages inspected again. Page numbers in V1 refer to the released PDF. Script and build success provide integrity and reproduction evidence only.
