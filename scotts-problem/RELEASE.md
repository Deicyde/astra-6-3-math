# RLS3 · Scott's problem · version 3.0.0

**December 12, 2026 · Tag `scott-v3.0.0` · Protocol_A tracked author verification**

This is the first joint release of [Two counterexamples to Scott's problem](paper/scott.pdf), following the tournament draft v2 and the separate Cohen note v1. It includes both complete proofs, the fixed-model theorem and the auxiliary arguments. The tag applies to the `scotts-problem/` subtree. It makes no claim about other projects in the repository.

## Review boundary

The author reviewed the proof at the digests in [Findings](verification/Findings.md), including the title, abstract, statements, relation of the two examples, and implications for consistency. See [PROJECT](PROJECT.md) for the quantifiers, [Inventory](verification/Inventory.md) for the dependency check and [Foundations](verification/Foundations.md) for auxiliary proofs. Protocol A is an informal author check. No outside review, peer review or formal proof is represented. The claims may still contain errors.

The evidence is bound by [SHA256SUMS](SHA256SUMS), which lists every release file except itself. The Git tag binds the manifest without a self-hash. The reviewed protocol is [edition 2, November 13, 2026](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md), blob `42379bdda79deed243db5dde53907128d4e5a497`.

## Reproduction

From the tagged checkout, with Python 3.10 or later and pdfLaTeX on PATH, run

```sh
cd scotts-problem
python verification/check.py
python verification/check.py --build
```

The first command checks the exact file set named by the manifest and SHA-256 values. The second repeats verification and runs the following command twice, with `SOURCE_DATE_EPOCH=1797033600` and `FORCE_SOURCE_DATE=1` in its environment. It creates the build directory if necessary.

```sh
pdflatex -interaction=batchmode -halt-on-error -output-directory=build paper/scott.tex
```

The published PDF stays in `paper/`. The copy in `build/` can differ bytewise across fonts, engines and working paths. Review any reported difference. No shell escape, network lookup, proof search or external data file is required by the source. Packages are geometry, amsmath, amssymb, amsthm, enumitem and hyperref with their usual dependencies.

The release run used CPython 3.12.16 and MiKTeX 25.3, pdfTeX 3.141592653-2.6-1.40.27, format 2025.3.30. Final typesetting produced 15 pages, zero unresolved references, no logged warnings and no overfull boxes. All pages were rendered with Poppler and inspected. No essential computation occurs in the mathematics. The artifact checks do not establish a theorem. A negative test in a separate temporary copy changes one source byte and requires a nonzero exit for the hash mismatch.

## Labor record

One authoring agent performed this release pass. Approximate observed active intervals on December 12 UTC were 10:09–10:14 for integration and auxiliary arguments (0.08 agent-hours), 10:14–10:18 for the application and findings review (0.07 agent-hours), and release assembly and verification from 10:18 onward. These intervals overlap the build work. The annotated tag records the end of preparation. No per-phase token counter was available for this pass. Token usage is unmeasured. The earlier discovery sessions are excluded. This measurement is local to this release.
