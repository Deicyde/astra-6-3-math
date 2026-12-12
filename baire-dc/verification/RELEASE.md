# Release v1.0.0

**R01 · 12 December 2026 · Protocol_A tracked author verification**

The release is the `baire-dc/` directory at the commit tagged [baire-dc-v1.0.0](https://github.com/elliotglazer/astra-6-3-math/tree/baire-dc-v1.0.0/baire-dc). The complete paper is dated 11 December 2026. This is the first release. It uses [Protocol_A, edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md), Git blob `42379bdda79deed243db5dde53907128d4e5a497`.

## R02 · Review object

The identifiers in [CLAIMS.md](CLAIMS.md), [SOURCES.md](SOURCES.md) and [FINDINGS.md](FINDINGS.md) apply to the following SHA-256 digests unless explicitly marked historical.

| File | SHA-256 |
| --- | --- |
| [Manuscript TeX](../manuscript/Baire_property_and_dependent_choice.tex) | `7b8f5176a6b6bcd8d8eaf55d1c5d9097d190e6624506c9d2ae11d7c28ffa6115` |
| [Manuscript PDF](../manuscript/Baire_property_and_dependent_choice.pdf) | `bc60b338ae72f5d6c0c320cdbfa1b2dd13c6f0aa5adced04b2f77910a290caab` |
| [Release checker](check.py) | `22b65ad6892443fd49847a5be4fd7ab8d63e310aa34e98d3c0351447f60795a0` |

[SHA256SUMS](../SHA256SUMS) binds all release files except itself. The tag's Git tree binds the manifest. Files are stored without end-of-line conversion. Future changes to the main result require a new version with a complete paper and renewed checks of the affected entries and their consumers.

## R03 · Mathematical closeout

The final author check covers the title, abstract, Theorem 1.1, Corollary 1.2, the intermediate claims including Theorems 5.5 and 6.1, and both other corollaries. The proof inventory traces their supporting arguments. The retraction and the scope restriction on lifting have been taken into account. No unresolved mathematical premise, source check or essential computation is known to the author. The assessment rests on informal reasoning and the published inputs in the source register. It remains possible that an error escaped these checks.

The prior section reviews and adversarial analysis are reported separately in [FINDINGS.md](FINDINGS.md). They include scrutiny of parts of the rewrite. No external-family review, human expert endorsement or formal proof is claimed.

## R04 · Reproduction

There are **zero essential mathematical computations**. The set recursions and finite tests in the article are definitions with mathematical proofs. There is no exhaustive machine search, numerical approximation, or external certificate on which a theorem depends.

The following checks concern the integrity and rendering of the artifacts. In a clean checkout of the tag, change to the `baire-dc/` directory and run the commands there with Python 3.12 or a compatible interpreter. The first command uses the standard library only. The second also requires Tectonic with its standard TeX bundle, and Poppler's pdftoppm.

```sh
python verification/check.py
python verification/check.py --rebuild
```

For the recorded run the locally cached TeX bundle was supplemented with the installed AMS article class and missing font sizes. The following PowerShell command reproduces that path on a machine with the same MiKTeX layout.

```powershell
python verification/check.py --rebuild --offline --tex-tree "$env:LOCALAPPDATA/Programs/MiKTeX"
```

The script builds a temporary copy of the exact TeX with Tectonic's untrusted mode and retained log, checks diagnostics, then compares every PPM page rendered from each PDF with the same Poppler invocation at `-scale-to 1200`. Temporary build inputs come from the local TeX installation and are not distributed. No bibliography database or ancillary figure is required. The PDF byte hash identifies the archived file. Build dates, engine or font changes can produce different PDF bytes, and changed font metrics can affect the raster test. A mismatch requires inspection.

**R05 · Recorded checks.** Python 3.12.14, Tectonic 0.17.0+20260731, Poppler 26.11.0, Windows. The successful release run produced

```text
SHA256SUMS OK for 10 files
TeX OK for 54 distinct labels and four bibliography keys
TeX rebuild OK
All 17 PPM page images agree at -scale-to 1200
```

The integrity check rejects an altered TeX file in a disposable copy of the release. Reproduction of that negative test from the `baire-dc/` directory uses only Python.

```python
from pathlib import Path
import shutil, subprocess, sys, tempfile

with tempfile.TemporaryDirectory() as tmp:
    dst = Path(tmp)
    for name in ("README.md", "PROJECT.md", "SHA256SUMS", ".gitattributes"):
        shutil.copy2(name, dst)
    for name in ("manuscript", "verification"):
        shutil.copytree(name, dst / name)
    with next((dst / "manuscript").glob("*.tex")).open("ab") as stream:
        stream.write(b"% changed")
    p = subprocess.run([sys.executable, "verification/check.py"], cwd=dst,
                       capture_output=True, text=True)
    assert p.returncode != 0 and "checksum mismatch: manuscript/" in p.stderr
```

The script checks the actual reference syntax of this document. Its regular expressions are not a general LaTeX parser. Matching pixels say nothing about the validity of an inference.

## R06 · Effort record

For this Protocol A pass a single authoring agent performed the review and packaging. Timed intervals on 12 December in UTC include the following work. Agent-hours below are the elapsed intervals for that one agent, rounded to three decimals.

| Activity | Observed interval | Elapsed | Agent-hours |
| --- | --- | --- | --- |
| Source and mathematical checks | 10:04:26–10:06:47 | 141 s | 0.039 |
| Initial build and release setup | 10:06:47–10:07:54 | 67 s | 0.019 |
| Scope, published applications and proof inventory | 10:07:54–10:13:42 | 348 s | 0.097 |
| Findings and recheck | 10:13:42–10:15:19 | 97 s | 0.027 |

These are measured intervals through the findings check. They exclude the final packaging and remote verification after that checkpoint. No per-phase token meter was available. The earlier research goal reported 618,983 tokens and 4,311 elapsed seconds in aggregate, with no reliable split between proof development, agent reviews and packaging. The later review round is separate. Missing measurements are left unestimated.
