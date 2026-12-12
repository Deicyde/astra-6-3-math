# BT-R1 · Release 1.0.0

**12 December 2026 · Tag `bt-v1.0.0` · Protocol_A tracked author verification**

This is the first release of [A five-piece Banach–Tarski decomposition
from one free ultrafilter](five-piece-banach-tarski.pdf).
The standard is [Protocol_A, edition 2, 13 November 2026](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md).
The author checked the complete informal proof against
[BT-T1](PROJECT.md), the [inventory](VERIFICATION.md) and
[findings](FINDINGS.md). The sole additional hypothesis for the upper
bound is a given free ultrafilter on the natural numbers. No external
theorem is needed for that implication or the lower bound. There is
no essential numerical computation, software axiom, search result or
random sampling step. Review is author-only. No claim of peer review,
independent verification or formalization is made.

## Reproduction

Use a checkout of the tag, with Python 3.10 or later. From the repository
root enter `banach-tarski/` and run the following commands. On systems where the Python executable
is named `python3`, substitute it for `python`.

```sh
python verify.py
python verify.py --rebuild
```

The second invocation also needs pdfLaTeX on the path. It copies just
the TeX file into a fresh temporary directory, runs the following command
three times there and compares the result with the release PDF.

```sh
pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode five-piece-banach-tarski.tex
```

The first invocation provides an installation-independent file check.
The second deliberately requires identical bytes. Different TeX versions,
fonts, format files or compression libraries may change PDF bytes.
A mismatch requires investigation of the build environment.

## Checks and preserved evidence

**BT-C1 · Input integrity.** [SHA256SUMS](SHA256SUMS) covers every
file in this project directory except the manifest itself. The tagged commit binds the
manifest. [verify.py](verify.py) checks the expected file list and
digests and rejects an in-memory copy of the source with one byte
appended. This verifies the identity of the reviewed materials relative
to the tag. It does not authenticate the tag or decide the theorem.

**BT-C2 · Clean rebuild.** The source omits volatile PDF metadata.
The reference environment was Windows, CPython 3.12.16, pdfTeX
3.141592653-2.6-1.40.27 (MiKTeX 25.3, format 2025.3.30),
LaTeX2e 2024-11-01 patch level 2, amsart 2.20.6, amsmath 2.17t,
amsfonts and amssymb 3.01, lmodern 1.6.1, geometry 5.9,
microtype 3.2a, PGF and TikZ 3.1.10, and hyperref 7.01l.
The result of the three-pass build was reproduced in a separate
temporary directory. The recorded checks are

```text
PASS  SHA-256 matched all 8 release files
PASS  Rejected a one-byte alteration in memory
Rebuilt PDF SHA-256  b2e03fd3ac59f54b0760e4926a6e453b3cf65a0aa3444c50c89cfc591e5a803a
PASS  Clean PDF rebuild matched all 360861 bytes
```

**BT-C3 · Presentation.** Poppler 26.11.0 reported four pages.
All six displayed equation labels and all four bibliography keys resolve.
The final log had no unresolved references, missing characters or
overfull or underfull boxes. The epstopdf package reported disabled
shell escape. No EPS input or conversion is used. The author inspected
the four rendered pages including both diagrams. To render again,
use a scratch directory and run

```sh
pdftoppm -scale-to 1030 -png /path/to/five-piece-banach-tarski.pdf page
```

The diagram uses rounded coordinates for illustration. BT-05 through
BT-08 in the inventory justify the geometric identities exactly.
No part of the argument rests on the rendering.

## Review effort

The manuscript predated this review. The available session timestamps
give the following approximate wall times through evidence assembly on
12 December UTC, with one author agent doing this review. They are
elapsed intervals, including tools, and exclude the original research.
The session did not expose a per-task token count or reliable time
accounting for the earlier mathematics. Those values are unavailable.

| Activity | Interval UTC | Elapsed |
| --- | --- | --- |
| Protocol and source review | 10:06:44–10:10:26 | 3 min 42 s |
| Proof clarification and manuscript build | 10:10:26–10:12:38 | 2 min 12 s |
| Reproduction tool and clean check | 10:12:38–10:13:32 | 54 s |
| Inventory and findings | 10:13:32–10:15:48 | 2 min 16 s |

The timing record ends before final packaging and Git transport. The
four intervals total 544 seconds (about 0.151 single-agent hours).
No work on other projects is included.
