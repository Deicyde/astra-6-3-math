# SV computation record for v1.3.0

Use the directory containing [PROJECT.md](../PROJECT.md) as the working directory. The [SHA-256 list](../SHA256SUMS) binds all inputs and logs shipped here. The [proof lock](../formal/proof-lock.json) pins the upstream proof and dependency trees. The complete list of mathematical uses is in [CLAIMS](CLAIMS.md). The one essential machine-checked argument is the proof of the logic input in E1. The other checks concern the distribution or illustrate an algorithm proved in the paper.

## E1. Proof of V and the named instance

The author reran E1 on 15 December 2026 using the pinned checkout and its existing build products. The source of the interface, lock, list of cache roots and replay driver are unchanged from [v1.1.0](https://github.com/elliotglazer/astra-6-3-math/blob/e87a54f3bcb4073b030dd234c3fe69af74d2fb35/smoothings-and-vaught/verification/COMPUTATIONS.md). The theorem export has the same SHA-256. For v1.3.0 the ten definition files and 23 linked ranges for the informal interpretation were rechecked at the pinned revision. See the [formal record](../formal/README.md#definition-checks-for-v120). Against the [v1.2.1 log](https://github.com/elliotglazer/astra-6-3-math/blob/28489a83997bc24d130992b87a2d6210a9f36432/smoothings-and-vaught/verification/lean-result.txt) the only change is the job position of an upstream message, moving from 2,204 to 2,255 of 2,832. Neither the logic root nor the export changed. This replay covers none of the new assertions of Appendix B.

**Specification.** Check the closed theorem [Smoothings.inputs](../formal/Spectrum.lean#L77-L81) against the registered solution. Its conjuncts give V, the countability, model spectrum, finite-model exclusion and thinness for the actual stage-omega sentence, and the equivalence with its model conditions. See the [interpretation of the types](../formal/README.md) for C01 and C37. The proof is a deduction with an inspectable term. No numerical search result or output log stands as a mathematical axiom.

**Tools used.** CPython 3.12.14, Git 2.50.1.windows.1, [Lean v4.35.0-rc3](https://github.com/leanprover/lean4/releases/tag/v4.35.0-rc3), Windows x86-64, compiler revision `470d5ce1400764999581fd26d5d72b00d990b0f4`, Lake 5.0.0-src+470d5ce. The original Windows compiler archive had SHA-256 `60dc217df401fda0878efd0d5fdead952e4c7459ecab6d02f8348d7bfa12cf97`. Use the matching release executables for leanexport, leanchecker and nanoda_bin. The upstream toolchain pin is in the lock. Use an isolated environment with Git, the correct Lake and the compiler on PATH, no user Lean search paths, and disk space for the checkout, cache, build and temporary term export. Building the upstream package runs its pinned code. Inspect it before use.

**Reproduction.** The driver [replay.py](../scripts/replay.py) uses only Python's standard library. For a new location outside the release, choose a path that does not already exist. The optional cache argument obtains the official Mathlib build cache for the [94 roots](../formal/cache-roots.txt). A short checkout path is useful on Windows.

```sh
python scripts/replay.py --fetch --cache ../sv-proof
```

For an existing clean, pinned proof checkout with the ten specified packages in its Lake package directory, use

```sh
python scripts/replay.py ../sv-proof
```

The author ran the second form with the pinned Windows installation, a dedicated temporary folder, LEAN_PATH empty, LAKE_NO_CACHE=1, GIT_ALLOW_PROTOCOL=file, GIT_OPTIONAL_LOCKS=0 and GIT_TERMINAL_PROMPT=0. The proof checkout and its ten locked package directories were the explicit safe directories for the Git process. The executable search path contained the pinned Lean bin directory, Windows System32 and Git. The Python interpreter was invoked by absolute path with -IB -X utf8. The Mathlib cache and earlier Lake products were already present. This is an incremental build with fresh statement elaboration, export and term checking. Neither a new download nor a full rebuild from an empty cache was performed in this run. The fetch option is provided to populate a new checkout. The recorded driver output has LF line endings.

**Checks and output.** [lean-result.txt](lean-result.txt) records the final driver output, including the exact hashes of the term exports. The procedure has five stages.

1. Check Git revisions, trees and clean status, the proof and configuration files, the package manifest and the compiler identity. The aggregate digest for 915 tracked Lean files hashes the UTF-8 concatenation in sorted path order of the lowercase SHA-256 hex digest, two spaces, relative path and LF for each file. This includes files that are never imported. It is a source inventory, not a claim that every file contains a proof.
2. Export the closure of `Nat.add_comm` and replay it with both checkers. Replace the proof value of the final theorem by its type, preserving file syntax. Require both checkers to fail with rejection diagnostics. The good export had five theorem records and no axioms. The control alone can be rerun with `--controls-only`.
3. Build the solution and Cli, then re-elaborate `Palomar/Solution.lean` and `Tests/SolutionAxioms.lean` with warnings as errors. The 2,832-job build reports one upstream deprecated import in a supporting module. See F10. In a temporary copy of the project statement, change aleph one to aleph zero. Require the imported theorem to fail the changed target by type mismatch.
4. Elaborate the unmodified project interface from the released bytes, again with warnings as errors. Check the axiom closures of both the imported declaration and the project root. Run `lake env leanexport Spectrum -- Smoothings.inputs` with the new module on the search path. The driver checks the theorem name and equality of the exported axiom list with the three expected names. The final term export contained **21,324 theorem records** and had SHA-256 `65048c5c9396b30419fa4088b11a557f6f207847797bd2fcf11a55a4d3da1bd7`.
5. Replay the same export using `lake env leanchecker --from-export` and `lake env nanoda_bin` with its generated configuration. The latter hard-fails on unpermitted axioms, with four threads and the natural number and string extensions enabled. Both accepted. Recheck the source lock. The temporary directory and exports are discarded on exit. They regenerate from the source inputs.

The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. These are the actual closures reported for both roots and the axioms in the final export. The script's name scan does not type-check proofs. The two checkers replay the terms. A different export order or toolchain may change a byte digest. Investigate any such difference against the locked sources, statement, toolchain, axiom and acceptance results. This run did not rerun the registry's Linux comparison pipeline.

**Trust boundary.** Source and build provenance, Lean elaboration and interpretation of the statements, ordinary Lean foundations, the release binaries and the operating environment are trusted as described in [the statement audit](../formal/README.md). Proving an interface coincides with a formal theorem does not check its informal application. No claim concerning the manifold is a Lean conclusion.

## E2. Rebuild and compare the paper

The paper is a standalone LaTeX source using `amsart`. All the references are in the file. For an ordinary build, use pdfLaTeX on `manuscript/smoothings-and-vaught.tex` in the manuscript directory until the cross-references stabilize. There are no separate figures, bibliography databases, local style files or further PDF processing steps.

To reproduce the release comparison use [rebuild.py](../scripts/rebuild.py), CPython 3.12.14, pypdf 6.21.4 and Poppler pdftoppm 26.11.0. The reference build used pdfTeX 1.40.27 (MiKTeX 25.3), LaTeX2e 2024-11-01 patch 2, amsart 2020/05/29 v2.20.6, geometry v5.9, fontenc v2.0v, Latin Modern v1.6.1, microtype v3.2a and hyperref v7.01l. The same font and package versions matter for pixel equality. The `--miktex` flag disables automatic package installation and can be omitted with TeX Live.

```sh
python scripts/rebuild.py --miktex --links
```

The script copies just the TeX file to a temporary directory, runs three pdfLaTeX passes with shell escape disabled and checks the final log. It verifies letter paper size, font embedding, internal destinations and document outline, and checks the link targets against the archived PDF. It then renders both PDFs at 1260 pixels on the long side with the same Poppler binary and compares SHA-256 digests of the corresponding PPM rasters. Use `--links` to list the distinct external URLs. Link checking here concerns the embedded addresses and internal targets. It does not establish availability of external sites.

The comparison matched all 43 pages, 36 outline entries, 163 named destinations, 170 internal links, 22 distinct external URLs and 27 embedded fonts. The final log had no missing characters, unresolved references, overfull or underfull boxes, or warnings. PDF timestamps and document IDs can differ across builds. The manifest gives the exact bytes of both distributed files.

## E3. Optional exact distance calculation

[balls.py](../scripts/balls.py) uses standard-library rational arithmetic on the **finite list of complement simplices** supplied to it. Appendix C and D9 specify how to generate the manifold and those local faces. The script implements only the final face calculation. It cannot establish that an arbitrary input covers the relevant part of the complement. No full expansion of the countable complex or search over all smoothings is performed.

```sh
python scripts/balls.py --self-test
echo '{"center":["2/3","1/7"],"radius":"1/7","zero_faces":[[[0,0],[1,0]]]}' | python scripts/balls.py
```

The example is a two-dimensional unit segment demonstrating tangency. The squared distance is `1/49`, the nearest point is `["2/3","0"]`, and the open and closed containment flags are true and false. Nine cases passed, including a proper subface, a vertex, a center in a face, 11- and 21-coordinate examples and equality at the radius. Ten invalid inputs were rejected. The proof of C42 uses the projection argument in D9.

**Exact interface.** Coordinates and the positive radius are JSON integers or quoted integer, fraction or decimal strings. Finite decimal exponents in strings are interpreted by powers of ten. Bare floating-point numbers are rejected. The output has reduced rational strings for the closest point and squared distance, and booleans for the two inequalities. CPython has a [decimal conversion limit](https://docs.python.org/3.12/library/stdtypes.html#integer-string-conversion-length-limitation). The reader accumulates at most nine new digits per step, multiplying by the power of ten for the length of that step. The writer uses division by a billion, padding each lower limb to nine digits. Thus it needs only short integer conversions, even for bare JSON integers and reduced fractions with long numerators or denominators. The guard stays enabled. Resource use still depends on input and output size.

**Additional checks.** The commands below need only CPython 3.12 and the [finite test suite](../scripts/test_balls.py).

```sh
python -X int_max_str_digits=640 scripts/balls.py --self-test
python scripts/test_balls.py
```

* The three additional self-tests exercise the failure in F31, a 4,601-digit bare integer with a long signed fraction, and a signed coordinate given in exponential form. Both the default guard and the reduced guard passed.
* Seed 1760447 gives 380 rational simplices of dimensions up to four in ambient dimensions 1, 2, 3, 4, 5, 11 and 21. Check each in both vertex orders. For the reported point $q$ and center $c$ solve independently for affine weights and require nonnegative weights summing to one. At every vertex $v$ require $(c-q)\cdot(v-q)\le0$. By linearity this holds on the simplex, and expanding $\|c-y\|^2$ for $y$ in it proves minimality. Recompute both containment flags from the exact norm. There were also 310 exact tangencies obtained by translating a barycenter in a spare perpendicular coordinate, and 380 rejections of a bad later face after a zero distance. All passed.
* With seed 3340591 and a short exhaustive enumeration the parser agreed with `Fraction` on 5,416 valid strings and 6,976 invalid ones. Signed quantities of 12 different lengths through 15,321 digits agreed with `Decimal` after normalizing leading zeros. Four complete command-line requests passed, including the original regression and a nontrivial 4,901-digit bare integer, each under limits 4,300 and 640. These checks use exact integer comparisons.

These finite checks test implementation behavior and leave the proof of the geometric search to Appendix C.

## E4. Release integrity

```sh
python scripts/verify.py --negative-test
```

[verify.py](../scripts/verify.py) checks the 21 payload digests, exact released file list, relative Markdown file targets, claim, source and finding numbering, manuscript bindings, and TeX labels and citations. It then damages a temporary copy of the Lean statement and requires rejection for a hash mismatch. A second control restores the Lean file, exchanges the two current manuscript digests in the findings table and refreshes the ledger digest in the temporary manifest. The check still has to reject the swapped TeX and PDF bindings. Both controls passed. A checksum is meaningful against a trusted copy of the manifest, such as the one in the specified Git tree. This check does not execute the formal proof. See [RELEASE](RELEASE.md) for the final run.

## E5. Finite flag and integral lattice checks

Run [flags.py](../scripts/flags.py) with CPython 3.12.14. It has no package dependencies.

```sh
python scripts/flags.py
```

* Take three columns at levels $(0,0,1)$. Enumerate all $7^3=343$ functionals, including zero. The script constructs the normalizing matrix and a proposed inverse, checks preservation of the flag by both, multiplies in both orders and compares the resulting functional with the cut indicator. All passed.
* Take all $2\times 2$ arrays with entries from 0 to 6 and nonzero determinant modulo 7. For each of the 2,016 matrices $R$ choose either coordinate line as the source and either as the target. For a line $i$ put $D_i=1$ on that line and $7$ on its complement. Compute the actual image set modulo seven. Compare it with the divisibility tests for $D_j^{-1}R D_i$ and $D_i^{-1}\operatorname{adj}(R)D_j$ over the integers. On every match verify both matrix products equal $\det(R)$ times the identity. The inverse has the adjugate numerator divided by the determinant. Only for unit determinant does this calculation alone give the integral inverse.
* Of 8,064 tests there were 1,008 matches, including 28 in which the chosen representative was unimodular. For all 7,056 mismatches the required divisibilities failed. These give negative controls for the flag condition.

These are regression tests for the formulas in Lemma 5 and Proposition 9. The infinite-dimensional argument, the integral boundary lift and the manifold construction are proved separately. The tests do not certify the general statements.
