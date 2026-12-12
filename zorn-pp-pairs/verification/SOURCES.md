# Foundations and source boundary

This is the background part of the [claim inventory](CLAIMS.md) for the [paper](../manuscript/zorn-pp-pairs.pdf) at version 1.0.0. The TeX and PDF hashes in that inventory identify the text checked here.

## Trust boundary

The metatheory is classical first-order ZFC. The proof uses elementary consequences of its axioms, detailed below, and proves the other facts it needs. There is no mathematical step delegated to a paper, preprint, computer search, external review or unpublished lemma. In particular the following are proved for the specific construction.

| Topic | Proof in the paper | Applications |
| --- | --- | --- |
| Free paired algebra and finite isometry extension | §§2–3 | A01–A04, G01–G03 |
| Boolean forcing, symmetric class, mixing and axioms | Appendix A | F01–F03, N01, C01, Z01–Z03, P01–P06, M01 |
| Countable chain condition and sequence closure | §4 | N01, N03, C01, Z01–Z02, P06 |
| Hereditary covers and full Collection | §§4–5 | N03, C01, Z02–Z03, P06, M01 |
| Least spaces for quotient elements and their codes | §§7–8 | P01–P06 |
| Descent to an actual transitive set | §9 | M01–M02 |

No published theorem is being imported, so there is no edition, erratum or final-text verification outstanding for a mathematical source. The paper makes no historical priority claim. The procedural source for the release is [Protocol A, edition 2, November 13, 2026](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md), read at the linked revision.

## S01 · Ordinary set and logical operations

The ground and M use Choice. N uses only the axioms verified for it in Appendix A, together with the specific closure arguments in the paper. K is checked separately.

* **Sizes.** The product of two countable well-ordered sets is countable by diagonal enumeration. A countable collection of countable sets in the ground admits simultaneous enumerations by Choice. Below the first uncountable ordinal, a countable set of ordinals has countable supremum by taking its union. Finite lists of countable ordinals can be well-ordered by their maximum, then in countable order inside each block, with a separate empty list. Every proper initial segment is countable. This gives the bound by the first uncountable cardinal in A02. For a countable alphabet the same coding by finite strings of integers suffices in G02–G03 and P02. Countably many countable classes cannot exhaust an uncountable family, as used in N01 and Z01.
* **Recursion.** Recursion over an ordinal or a well-founded set relation uses agreement on overlaps by induction. For a point whose predecessors have solutions on their respective downward closures, Replacement collects their unique solutions. Their union, extended at the point, solves the next closure. A minimal failure would contradict this step. This argument also constructs the name hierarchy up to any required ordinal and the ranks used in F01–F03. For the sorted rank recursions, the finitely many ranks can be bounded by a fixed ordinal above the starting ranks. Lexicographic order on the resulting fixed-length tuples is a well-order. For the actual countable collapse in M01 ordinal recursion on the assigned labels suffices.
* **Satisfaction.** With a set as domain, the assignments to a finite list of variables form a set. Interpret atomic formulas by membership and equality, take Boolean operations on the sets of satisfying assignments and use projection for existential quantifiers. Recursion on finite formulas gives a set of truth decisions for a set of codes. This is used in N03, C01 and M01. Soundness for a set model follows by induction on first-order proofs since the equality rules, axioms and inference rules preserve truth at every assignment. M02 applies this to any proposed finite derivation.
* **Local use of choice.** The well-orders and countable simultaneous selections in the algebra, name construction and extraction are in the ground. The selections of covers of a countable sequence, the long chain construction and the choice of preimages for a countable target use Choice in M. N01 takes the resulting countable sequences back into N where required. In N, a nonempty covered set admits an onto map by fixing one element to fill unused inputs. The finitely many witnesses needed for the alternatives in P06 can be taken by finitely many existential instantiations. Unique definitions and a least integer search handle the indexed assignments in P02–P05.

## S02 · Elementary linear algebra

For A01–A04 and G01–G03 all scalar spaces use the two-element field. A basis is extended by traversing a well-order in the ground. In finite dimension, evaluation of k independent linear forms has rank k, since otherwise a nonzero functional vanishing on its image would give a dependence. A functional annihilating a proper subspace is obtained by completing a basis and prescribing value one on one added vector. This proves the finite duality assertions used in Lemmas 2.1 and 3.1 without identifying either infinite space with the full dual of the other.

For a finite perfect pair with dual bases xᵢ, yᵢ, the upper projection sends a vector v to the sum of the xᵢ weighted by the pairings of v with yᵢ. The lower projection is dual. Subtraction leaves the relevant orthogonal complements. These formulas give the direct splitting and commute with simultaneous transport of both bases, as needed in G01, G03 and C01. Any finite-dimensional space over this field has finitely many elements and finitely many ordered bases. Its one-dimensional subspaces have a unique nonzero element, used in Z01 and P04–P05.

## S03 · Binary product forcing

All uses are in F01–F03 or consume those entries. A finite binary assignment determines a nonempty clopen cylinder. Two such cylinders intersect exactly when their assignments agree on the common bit domain. Their intersection then corresponds to the union. Every open set is a union of these cylinders by definition of the product topology. The completion, quantifier rules, witness localization and transport are given in Appendix A. Lemma 4.1 and §7.2 supply the specific countable mixing and density arguments. None requires a generic filter over the entire universe in the ground.
