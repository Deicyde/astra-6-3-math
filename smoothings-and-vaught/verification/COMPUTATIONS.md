# SV computation record for v1.0.0

Use the directory containing [PROJECT.md](../PROJECT.md) as the working directory. The [SHA-256 list](../SHA256SUMS) binds all inputs and logs shipped here. The [proof lock](../formal/proof-lock.json) pins the upstream proof and dependency trees. The complete list of mathematical uses is in [CLAIMS](CLAIMS.md). The one essential machine-checked argument is the proof of the logic input in E1. The other checks concern the distribution or illustrate an algorithm proved in the paper.

## E1. Proof of V and the named instance

**Specification.** Check the closed theorem [Smoothings.inputs](../formal/Spectrum.lean#L77-L81) against the registered solution. Its conjuncts give V, the countability, model spectrum, finite-model exclusion and thinness for the actual stage-omega sentence, and the equivalence with its model conditions. See the [interpretation of the types](../formal/README.md) for C01 and C37. The proof is a deduction with an inspectable term. No numerical search result or output log stands as a mathematical axiom.

**Tools used.** CPython 3.12.14, Git 2.50.1.windows.1, [Lean v4.35.0-rc3](https://github.com/leanprover/lean4/releases/tag/v4.35.0-rc3), Windows x86-64, compiler revision `470d5ce1400764999581fd26d5d72b00d990b0f4`, Lake 5.0.0-src+470d5ce. The downloaded Windows compiler archive had SHA-256 `60dc217df401fda0878efd0d5fdead952e4c7459ecab6d02f8348d7bfa12cf97`. Use the matching release executables for leanexport, leanchecker and nanoda_bin. The upstream toolchain pin is in the lock. Use an isolated environment with Git, the correct Lake and the compiler on PATH, no user Lean search paths, and disk space for the checkout, cache, build and temporary term export. Building the upstream package runs its pinned code. Inspect it before use.

**Reproduction.** The driver [replay.py](../scripts/replay.py) uses only Python's standard library. For a new location outside the release, choose a path that does not already exist. The optional cache argument obtains the official Mathlib build cache for the [94 roots](../formal/cache-roots.txt). A short checkout path is useful on Windows.

```sh
python scripts/replay.py --fetch --cache ../sv-proof
```

For an existing clean, pinned proof checkout with the ten specified packages in its Lake package directory, use

```sh
python scripts/replay.py ../sv-proof
```

The author ran the second form on a freshly populated checkout after separate pinned Git fetches, an official Mathlib cache download of 1,892 files, and a first full `lake build Palomar.Solution Cli`. The same checkout was used to replay the expanded final statement. The fetch wrapper is provided for convenience. There was no second from-scratch download through that wrapper. The build used `LEAN_NUM_THREADS=5` and `LAKE_NO_CACHE=1` with a dedicated Mathlib cache directory. The explicit cache request and Lake's automatic cache behavior are separate. Without `--cache`, prerequisites not already available need to be built. No changes to the upstream proof sources were made.

**Checks and output.** [lean-result.txt](lean-result.txt) records the final driver output, including the exact hashes of the term exports. The procedure has five stages.

1. Check Git revisions, trees and clean status, the proof and configuration files, the package manifest and the compiler identity. The aggregate digest for 915 tracked Lean files hashes the UTF-8 concatenation in sorted path order of the lowercase SHA-256 hex digest, two spaces, relative path and LF for each file. This includes files that are never imported. It is a source inventory, not a claim that every file contains a proof.
2. Export the closure of `Nat.add_comm` and replay it with both checkers. Replace the proof value of the final theorem by its type, preserving file syntax. Require both checkers to fail with rejection diagnostics. The good export had five theorem records and no axioms. The control alone can be rerun with `--controls-only`.
3. Build the solution and Cli, then re-elaborate `Palomar/Solution.lean` and `Tests/SolutionAxioms.lean` with warnings as errors. The 2,832-job build reports one upstream deprecated import in a supporting module. See F10. In a temporary copy of the project statement, change aleph one to aleph zero. Require the imported theorem to fail the changed target by type mismatch.
4. Elaborate the unmodified project interface from the released bytes, again with warnings as errors. Check the axiom closures of both the imported declaration and the project root. Run `lake env leanexport Spectrum -- Smoothings.inputs` with the new module on the search path. The driver checks the theorem name and equality of the exported axiom list with the three expected names. The final term export contained **21,324 theorem records** and had SHA-256 `65048c5c9396b30419fa4088b11a557f6f207847797bd2fcf11a55a4d3da1bd7`.
5. Replay the same export using `lake env leanchecker --from-export` and `lake env nanoda_bin` with its generated configuration. The latter hard-fails on unpermitted axioms, with four threads and the natural number and string extensions enabled. Both accepted. Recheck the source lock. The temporary directory and exports are discarded on exit. They regenerate from the source inputs.

The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. These are the actual closures reported for both roots and the axioms in the final export. The script's name scan does not type-check proofs. The two checkers replay the terms. A different export order or toolchain may change a byte digest. Investigate any such difference against the locked sources, statement, toolchain, axiom and acceptance results. This run did not rerun the registry's Linux comparison pipeline.

**Trust boundary.** Source and build provenance, Lean elaboration and interpretation of the statements, ordinary Lean foundations, the release binaries and the operating environment are trusted as described in [the statement audit](../formal/README.md). Proving an interface coincides with a formal theorem does not check its informal application. No claim concerning the manifold is a Lean conclusion.

## E2. Rebuild and compare the paper

[rebuild.py](../scripts/rebuild.py) compiles the released source in a temporary directory, checks for missing characters, undefined references and overfull boxes, verifies page size and internal destinations, adds only running heads and metadata and compares the output to the archived PDF. It checks the link inventory and exact SHA-256 equality of corresponding page rasters rendered by the same Poppler binary. It does not promise equal PDF bytes across builds. Both PDF and TeX are bound in the manifest.

Use Tectonic 0.17.0+20260731, reportlab 4.4.9, pypdf 6.21.4 and Poppler pdftoppm 26.11.0. The reference run used LaTeX2e 2021-11-15 patch 1, article 2021/10/04 v1.4n, hyperref 2022-02-21 v7.00n and geometry 2020/01/02 v5.9. Install the two Python packages in a suitable environment. Use either the default resources or cached resources with the corresponding MiKTeX font tree.

```sh
python scripts/rebuild.py
python scripts/rebuild.py --cached --font-root /path/to/MiKTeX/fonts
```

The author used the second invocation. The result was 23 pages, 79 named destinations, 93 internal links and 15 distinct external URLs. All 23 rasters matched at 1260 pixels on the long side. Use `--links` for the URL list. F10 and F13 record the font diagnostics and visual review. Different fonts or bundles can affect page breaks and bitmaps. The editable TeX requires no project macro files.

## E3. Optional exact distance calculation

[balls.py](../scripts/balls.py) uses standard-library rational arithmetic on the **finite list of complement simplices** supplied to it. Appendix C and D9 specify how to generate the manifold and those local faces. The script implements only the final face calculation. It cannot establish that an arbitrary input covers the relevant part of the complement. No full expansion of the countable complex or search over all smoothings is performed.

```sh
python scripts/balls.py --self-test
echo '{"center":["2/3","1/7"],"radius":"1/7","zero_faces":[[[0,0],[1,0]]]}' | python scripts/balls.py
```

The example is a two-dimensional unit segment demonstrating tangency. The squared distance is `1/49`, the nearest point is `["2/3","0"]`, and the open and closed containment flags are true and false. Eight cases passed, including a proper subface, a vertex, a center in a face, a 21-coordinate example and equality at the radius. Six invalid inputs were rejected. These are tests of the arithmetic implementation. The general conclusion C42 follows from the projection argument.

## E4. Release integrity

```sh
python scripts/verify.py --negative-test
```

[verify.py](../scripts/verify.py) checks the 19 payload digests, exact released file list, relative Markdown file targets, claim and source numbering, manuscript bindings, and TeX labels and citations. It then damages a temporary copy of the Lean statement and requires rejection for a hash mismatch. A checksum is meaningful against a trusted copy of the manifest, such as the one in the specified Git tree. This check does not execute the formal proof. See [RELEASE](RELEASE.md) for the final run.
