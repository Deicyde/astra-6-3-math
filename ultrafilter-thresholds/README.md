# Free ultrafilters and conservativity at finite types

[Paper](manuscript/ultrafilter-thresholds.pdf) · [TeX](manuscript/ultrafilter-thresholds.tex) · [Statements and conventions](PROJECT.md) · [Release 1.0.0](verification/RELEASE.md)

Let $\mathsf U_n$ assert that there is a nonprincipal ultrafilter on $V_{\omega+n}$. Assuming that ZF is consistent, the least $n$ for which adding $\mathsf U_n$ preserves the indicated consequences is as follows.

| Sentences | ZF | ZF + DC |
| --- | --- | --- |
| Second-order arithmetic | 4 | 0 |
| $\Pi^{d+1}_2$ for each finite $d\ge 1$ | $d+3$ | $d+3$ |

Theorem 1.1 gives a single lightface $\Sigma^1_4$ separation. Even a set choosing one of every two complementary $E_0$-classes implies the separating sentence. Sections 3–8 give the proof. The sentence describes enough of a sequence of inner models to rule out a free ultrafilter on $\mathcal P^2(\mathbb R)$ in *every* universe satisfying its negation.

Theorem 1.2 concerns two outer blocks ranging over subsets of $V_{\omega+d}$, with arbitrary quantifiers through $V_{\omega+d}$ in the matrix. See §2 for the common upper bound and §§9–11 for the lower bounds. Corollary 1.4 gives bounds for the unrestricted language through $V_{\omega+d}$ when $d\ge2$.

**[Protocol_A tracked author verification](verification/RELEASE.md)** covers the [claim inventory](verification/CLAIMS.md), [background arguments](verification/FOUNDATIONS.md), [source checks](verification/SOURCES.md) and [findings](verification/FINDINGS.md). No independent peer review or formal verification is claimed. From this directory run `python scripts/verify.py` to check the delivered files and `python scripts/build.py` to reproduce the PDF.
