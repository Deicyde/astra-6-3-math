# Forceable $V=\mathrm{HOD}$ and the order of grounds

[**Read the paper**](manuscript/forceable-hod.pdf) · [Standalone TeX](manuscript/forceable-hod.tex) · [Verification record](verification/RELEASE.md)

**v1.0.0 · 12 December 2026 · Research draft**

Can $V=\mathrm{HOD}$ hold in a set-forcing extension while failing in every ground? This paper proposes a positive answer to that consistency question relative to ZFC. Equivalently, the proposed model refutes the implication from forceability to the existence of a ground satisfying $V=\mathrm{HOD}$. Its grounds, ordered by reverse inclusion, form a continuous descending chain indexed by the ordinals. With the refinement of Appendix A, each successor ground is the HOD of its predecessor, and each limit ground is the intersection of the earlier grounds.

## Verification

**Protocol_A tracked author verification** under [edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md). This is an AI-generated research manuscript with an informal proof. Earlier same-family AI reviews examined previous drafts. The [findings ledger](verification/FINDINGS.md) preserves their objections and identifies the revisions. No external peer review or formal verification is claimed.

| Record | Contents |
| --- | --- |
| [Project scope](PROJECT.md) | Targets, hypotheses, parameters and conventions |
| [Claim inventory](verification/CLAIMS.md) | 49 checks with links to the TeX, dependencies and consumers |
| [Source register](verification/SOURCES.md) | Published statements, applications and limits of the citations |
| [Supplementary arguments](verification/ARGUMENTS.md) | Proofs of inputs cited from a preprint and details of collapse absorption |
| [Findings](verification/FINDINGS.md) | Counterexamples to earlier formulations, repairs and remaining limitations |
| [Release](verification/RELEASE.md) | Review scope, [file hashes](SHA256SUMS), reproduction and effort record |

For the simultaneous extension and limit arguments, start with C15 and C23–C29 in the inventory and F05–F13 in the findings. C41 treats the finite-fragment consistency argument.

## Reproduction

From this directory run

```sh
python verification/check.py --negative-test
python verification/check.py --rebuild
```

The first command checks the package and tests deliberate damage on temporary copies. The second also compiles the standalone source twice with pdfLaTeX and compares every rendered page with the archived PDF using Poppler. [The checker](verification/check.py) verifies the artifacts and their cross-references. Mathematical correctness rests on the arguments.
