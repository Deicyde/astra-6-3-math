# Two counterexamples to Scott's problem

[Read the paper (PDF)](paper/scott.pdf) · [TeX](paper/scott.tex) · [Scope](PROJECT.md) · [Proof supplement](verification/Foundations.md) · [Release record](RELEASE.md)

**Version 3 · December 12, 2026 · Protocol_A tracked author verification**

Does every Scott set occur as the standard system of a nonstandard model of Peano arithmetic? The paper gives two forcing proofs of independence from ZFC. Both counterexamples can have size $\aleph_2$ with continuum $\aleph_2$.

- **Cohen arrays, §§2–3.** The constructed $X$ consists of all reals of $L(X)$. Even the outer ZFC universe has no model realizing $X$.
- **Tournaments, §§4–8.** The constructed $S$ omits the halting problem. Every PA standard system containing $S$ contains the halting problem.
- **A fixed model, §9.** In ZFC alone a realizable target of size $\aleph_1$ can obstruct adding one real to a prescribed model by elementary extension.

The constructions are separate. In particular the first set contains the halting problem. The second omits it.

## Verification

Start with the [claim and application inventory](verification/Inventory.md) and [findings and changes](verification/Findings.md). The [release record](RELEASE.md) gives the tag, hashes, build commands, scope of review and limitations. This is author verification of an informal proof. There is no claim of independent review, peer review or formal proof.

This work grew out of Elliot Glazer's research on standard systems and a collaboration with Astra. The two constructions in this paper are the Cohen and tournament arguments developed in that collaboration. See the [provenance record](verification/Findings.md#provenance) for the distinction from a separate random-forcing argument.
