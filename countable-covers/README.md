# Countable covers of the reals in $L(S,\mathbb R)$

[Paper](manuscript/countable-covers.pdf) · [TeX](manuscript/countable-covers.tex) · [Theorems and conventions](PROJECT.md) · [Release 1.0.0](verification/RELEASE.md)

**Theorem 1.1.** In ZF, if $S$ is a set of ordinals, no sequence in $L(S,\mathbb R)$ covers the reals by sets countable in the ambient universe. This rules out even a boldface projective decomposition.

Each individual countable set of reals has a real code. The question is whether one can collect the sections into a sequence. Theorem 1.2 treats a whole ordinal-indexed family at once. If an ambient countable cover by countable sets exists, all sections of reals in the family without a perfect subset lie in one countable set. In the proof a fixed family can be evaluated over many different small Boolean algebras. Formula (3.1) handles the passage from an algebra to one that can also name a witness.

**[Protocol_A tracked author verification](verification/RELEASE.md)** covers the [proof inventory](verification/CLAIMS.md), [background arguments](verification/FOUNDATIONS.md), [source record](verification/SOURCES.md) and [findings](verification/FINDINGS.md). The checks are informal. No independent review or formal verification is claimed.

From this directory run `python scripts/verify.py` and `python scripts/build.py` to check the release files and reproduce the PDF. The [release record](verification/RELEASE.md) includes the conditions for a byte comparison.
