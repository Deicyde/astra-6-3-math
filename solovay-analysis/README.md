# Solovay analysis and the projective consequences of ZF

[Read the paper · 39 pages](manuscript/solovay-analysis.pdf) · [TeX](manuscript/solovay-analysis.tex) · [Proof inventory](verification/CLAIMS.md) · [Release notes](verification/RELEASE.md)

Does Solovay analysis prove every theorem of ZF expressible in second-order arithmetic? The paper gives a negative answer assuming the consistency of ZF. It constructs a lightface $\Sigma^1_4$ sentence $\Phi$ with

$$
\mathrm{ZF}\vdash\Phi^*,\qquad
\operatorname{Con}(\mathrm{ZFC})\Longrightarrow
\operatorname{Con}(\mathrm{SA}+\neg\Phi).
$$

Here SA is $Z_2$ with projective dependent choice, Lebesgue measurability, the Baire property and the perfect set property, all with real parameters. Under the two hypotheses of §1, ZF supplies one countable bound on a family of constructible cofinalities. The model built in §§2–17 contains a real defeating each proposed bound. The argument allows nonstandard integers.

## Verification and reproduction

[Release 1.0.0](https://github.com/elliotglazer/astra-6-3-math/tree/solovay-analysis-v1.0.0/solovay-analysis) · 12 December 2026 · **Protocol_A tracked author verification** under [edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md)

This AI-generated research manuscript has an author-maintained record of the mathematical checks. It has no independent peer review or proof-assistant certification.

| To inspect | Record |
| --- | --- |
| Exact statement, model conventions and bounds | [Project brief](PROJECT.md) |
| The proof and its dependencies | [A01–A30](verification/CLAIMS.md) |
| Background arguments and source applications | [F01–F05](verification/FOUNDATIONS.md) · [S01–S06](verification/SOURCES.md) |
| Earlier objections and changes to the draft | [R01–R13](verification/FINDINGS.md) |
| Reproduction, versions and scope | [Release record](verification/RELEASE.md) · [SHA-256 manifest](SHA256SUMS) |

From the repository root, with Python and pdfLaTeX on the path, run the following commands.

```sh
python solovay-analysis/scripts/verify.py
python solovay-analysis/scripts/build.py
```

The first command checks the release files. The second compiles a fresh copy under `solovay-analysis/build/`. Both leave the distributed manuscript intact.
