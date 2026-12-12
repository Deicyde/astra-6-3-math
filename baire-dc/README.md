# The Baire property and dependent choice of length $\omega_1$

[Read the paper (PDF)](manuscript/Baire_property_and_dependent_choice.pdf) · [LaTeX source](manuscript/Baire_property_and_dependent_choice.tex) · [Release v1.0.0](verification/RELEASE.md)

This manuscript proposes a new proof of two relative consistency assertions from ZF. The first gives full dependent choice of length $\omega_1$ together with the Baire property for all sets of reals. The second gives ZFC, the Baire property for every boldface projective set, and meagerness of every union of $\omega_1$ meager sets.

The construction alternates tree amalgamation with products of Universal Meager forcing. Its central step is the extension theorem for sequences of automorphisms, Theorem 5.5 on pages 9–13. The countable chain condition follows in Theorem 6.1 on page 13. Sections 7 and 8 give the two models. The question about arbitrary mixed Cohen quotients remains separate.

## Verification record

**Protocol_A tracked author verification**, [edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md), 12 December 2026.

This is an AI-generated research manuscript. The author check covers this release. Earlier AI reviews of the same model family examined drafts and selected revisions. The paper has had no external peer review or proof-assistant verification. The review standard does not guarantee correctness.

| Record | Where to look |
| --- | --- |
| [Project scope](PROJECT.md) | Precise assumptions, targets and bounds |
| [Proof inventory](verification/CLAIMS.md) | Dependencies, applications and checks of the announced results |
| [Source register](verification/SOURCES.md) | Published statements, corrections, conventions and elementary arguments |
| [Findings](verification/FINDINGS.md) | Objections, the restriction to countable exceptional sets and subsequent checks |
| [Release and reproduction](verification/RELEASE.md) | Hashes, build commands, tests and limitations |

The targets appeared in [Judah and Shelah (1993)](https://doi.org/10.1007/BF02760952). That paper was [retracted in 2020](https://doi.org/10.1007/s11856-020-2083-z). The present proof does not assume its conclusions or preservation arguments.

From the repository root, run `python baire-dc/verification/check.py` to check [the release manifest](SHA256SUMS) and the manuscript's internal references. The proof has no computer-dependent mathematical step.
