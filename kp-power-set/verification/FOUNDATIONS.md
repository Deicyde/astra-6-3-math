# Background arguments

[Claim inventory](CLAIMS.md) · [Sources](SOURCES.md) · [Findings](FINDINGS.md) · [Release](RELEASE.md)

The following arguments fix the background facts used repeatedly. The metatheory has full Separation, Replacement, Power Set, Foundation and Choice. In weaker internal structures only the explicitly indicated fragments are used. In particular, these arguments do not confer Collection, Choice or Power Set on a final object model.

## F01 · Logic and interpretations

**Uses.** KP §§1–2 and 6–8.

For a countable first-order language one may code syntax, finite assignments and substitutions by finite lists of integers, using an effective pairing. Recursion on subformulas gives satisfaction on a set structure. With a real coding a countable domain, all the compositional clauses for a proposed satisfaction relation are arithmetic in the two codes. Induction on standard formulas gives uniqueness. A countable effectively specified list of axioms can be checked by quantifying over numbers. Truth of one fixed formula in a definable class is obtained by relativizing its quantifiers. This last observation provides no uniform class truth predicate.

An interpretation translates equality to the specified equivalence, each other atom to the induced invariant relation and each quantifier to a quantifier guarded by the representing domain. Induction on formulas equates this translation with satisfaction on the quotient. Total functional isomorphisms of the double interpretations give returns. With a fixed finite list of such translation algorithms, closure of computably enumerable axioms under translations is computably enumerable by dovetailing over finite chains. If the initial assertions hold in a pair of structures realizing the specified maps, induction along those chains proves consistency of both enumerations.

For completeness and compactness in the languages used here, soundness follows by induction on proofs. A finitely satisfiable collection is syntactically consistent since any proof is finite. In each sort adjoin countably many fresh constants. Extend a consistent theory by deciding the enumerated sentences one by one, choosing a consistent side. For a positive existential sentence use a fresh witness constant. An inconsistency with the witness could be generalized over that fresh constant to contradict the existential sentence. Give every sort a constant. The union is consistent, complete for the enlarged language and witnessed. Closed terms modulo proved equality, with the proved atomic relations, give a countable model by induction on formulas.

## F02 · Recursion, hulls and collapse

**Uses.** KP §§2–4, 8 and Appendix A.

On a well-founded set relation with a uniquely defined next value, two correct histories on predecessor-closed subdomains agree on their intersection by a least discrepancy. If some argument had no history, take a minimal one, collect histories for its predecessors, unite the compatible graphs and add the required value. This contradiction gives totality. Applying the rule $x\mapsto\sup\{r(y)+1:y\,E\,x\}$ gives ranks, and $x\mapsto\{\pi(y):y\,E\,x\}$ gives the transitive collapse. In the extensional case equality of values implies equality of predecessors by induction on the greater of the two ranks, hence equality of arguments. The construction is unique, and its rank function certifies well-foundedness in any transitive overmodel with the same ordinals. A tree on a set with no infinite branch is well-founded under strict extension in ZFC. Otherwise successive choices in a subset with no maximal node build a branch. Where only KP is available, KP §3 supplies the more restrictive recursion argument. For the collapse there the initial ranks are already given.

For a set structure in a countable language, well-order the domain and assign each existential formula its least available witness as a function of the parameters. Close the generators under these functions in $\omega$ steps. Induction on formulas proves elementarity because every true existential statement on the hull has a witness there. The hull has size at most the greater of $\aleph_0$ and the generator size, by the count of finite terms. Multiple sorts and specified relations can be handled in the same closure. A transitive set included pointwise is fixed pointwise under collapse by membership induction. In KP §8 this fixes the parameters and arguments even when it shrinks the witness.

## F03 · Cardinals, filters and products

**Uses.** KP §§3 and 6–8 and Appendix A.

For an infinite well-ordered cardinal $\lambda$, order pairs by maximum, breaking ties lexicographically. Each proper initial segment has size less than $\lambda$ by induction on infinite cardinals, with finite pairs at the base. This gives $\lambda^2=\lambda$, and then the same bound for finite lists and countable unions of sets of size at most $\lambda$ under Choice. A cofinal list of length at most $\lambda$ in $\lambda^+$ would be a union of at most $\lambda$ sets of size at most $\lambda$, a contradiction. For Cantor's inequality use the subset of arguments absent from their own images. The diagonal works on the domain of a partial surjection as well. Finite iterates of direct image preserve injectivity because preimage recovers the input.

Extend a proper filter on a set by well-ordering its power set, adjoining each subset when this preserves propriety and its complement otherwise. At a limit take the union. The result decides every subset. For $\omega$ start with the cofinite filter.

In a product of nonempty structures modulo an ultrafilter, identify functions equal on a large set and interpret relations by largeness of their coordinate truth sets. Induction on formulas gives the same criterion for truth. Complementation uses the ultrafilter property, conjunction uses finite intersection, and at an existential formula choose witnesses coordinatewise on the large set and arbitrary values elsewhere. This is the ultraproduct argument used with the cofinite filter extended above. All choices in it are external.
