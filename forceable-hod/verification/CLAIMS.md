# Claim and application inventory

**Author review of [v1.0.0](RELEASE.md) · 12 December 2026**

Line links refer to the [complete release TeX](../manuscript/forceable-hod.tex), with equal content in the [45-page PDF](../manuscript/forceable-hod.pdf). The entries below connect the [targets](../PROJECT.md), the [published sources and elementary bridges](SOURCES.md), the [supplementary proofs](ARGUMENTS.md) and the [findings](FINDINGS.md). Each check records the author's assessment. Earlier reviewers' conclusions apply to their own versions.

| Reading path | Checks |
| --- | --- |
| Ground criterion and local forcing | C01–C08 |
| Restoration and preparation | C09–C21 |
| Simultaneous extension and distributivity | C22–C29 |
| Class forcing and Power Set | C30–C32, using the general implication C18 |
| Quotients, intersections and recovery | C33–C39 |
| Main proof, its consistency strength and generic HOD | C40–C42 |
| Stronger conclusion, sharp bounds and controls | C43–C49 |

The inputs on each entry are the substantive steps used in addition to ordinary logic and the stated ambient axioms. S-numbers identify the common source checks and A-numbers the supplementary arguments. Arrows within an induction apply at earlier stages. In particular C04 and C06 are successive cases of the rank induction. C13 defines legality before C16 proves that the actual projected tuples are admissible. C18 is deliberately placed before both of its uses. The forcing theorem for rectangles is first available in C32.

### C01 · Ground enumeration criterion, Lemma 1.1

[L167–207](../manuscript/forceable-hod.tex#L167-L207) · Inputs S01, S04, S05, S10 · Used in C40

For any ground $W$, containment of $K$ and exclusion of $K$ as a ground give $K\subsetneq W$. The first index at which $W$ fails to be contained exists by the intersection hypothesis and has a least witness by Separation on a bounded segment. Continuity rules out a limit. Choice in $W$ turns a witness into an ordinal set outside $X_{i+1}$ since the collapse would otherwise recover the witness there. The second half of (1) puts $x_i$ in $W$, then the first gives every member of $X_i$. For $i=0$ the old parameters are OD by (i) at $W=V$. The canonical relative constructible order supplies individual definitions, including definitions of every hereditary member.

### C02 · The regular scale and the two heights

[L209–243](../manuscript/forceable-hod.tex#L209-L243), [L302–336](../manuscript/forceable-hod.tex#L302-L336), [L918–948](../manuscript/forceable-hod.tex#L918-L948) · Inputs S01, S02, S04 · Used in C12, C13, C20, C30, C35

In $L$ below its first inaccessible, or throughout $L$ if there is none, the next infinite regular after any listed cardinal is its successor. At a nonzero limit $b$, the supremum of the earlier regulars is a singular limit cardinal with cofinality $\operatorname{cf}b$. This gives $|b|\le\theta_b<\kappa_b$, with $|i|<\kappa_i$ at successors too. The table at $i$ uses $\rho=\kappa_{i+1}$, whereas a term at a cut $i$ uses the smaller bound $\theta_i$. The two scales serve different purposes.

### C03 · Perfect trees and partial maps

[L342–385](../manuscript/forceable-hod.tex#L342-L385) · Inputs S01, S12, S14 · Used in C04, C05, C06, C43

A common node of nested trees has a common successor by finite branching. At a limit of fewer than $\kappa$ choices take a union. Along the resulting path intersect the clubs of splitting heights, with the finite case at $\omega$ handled separately. This gives literal intersection. A divergence of paths is exactly a splitting choice. Consequently the map matching choices transports splits, including limit splits. At a nonsplitting limit either earlier splits are cofinal or a final segment is unique. The image tree is closed in either case. Restriction to a cylinder on either tree has a cylinder preimage.

### C04 · Preliminary ranks, inheritance and certificates

[L386–462](../manuscript/forceable-hod.tex#L386-L462) · Inputs C03, S02, S14 · Used in C05, C06, C07, C43

The induction hypotheses are clopen comparison in the later tree, local action of the old generators and local coverage by older marked families. In a preliminary intersection use a sufficiently late term for each earlier comparison. For equal ranks intersect fewer than $\kappa$ relatively clopen tests. For the image calculation one long cylinder works for all terms on the chosen route and injectivity commutes with intersection there. The same-rank closure is local near each path of a qualifying intersection. Thus the ranks of a decreasing sequence cannot fall. They stabilize or are cofinal at a preliminary rank of cofinality $<\kappa$. In both cases the union of the certificates suffices. This induction step for a preliminary rank uses only preceding ranks and their generators.

### C05 · Fresh ranks and the decision task

[L463–521](../manuscript/forceable-hod.tex#L463-L521) · Inputs C03, C04, S01, S02 · Used in C06, C07, C08, C43, C47

Each side has a separate seed below every old condition. Initial segments, maps and tasks at a fixed history have size at most $\kappa$ since $\kappa^{<\kappa}=\kappa$. Schedule a set of at most $\kappa$ recurring requirements on $\kappa$ passes using a bijection of $\kappa$ with its square. Each route of length $<\kappa$ has an old lower bound by the preceding rank calculation. At a limit pass the union of earlier splits splits in each earlier leaf. Even with that split prescribed, the first child has some undecided index. Refine the second child first to decide it and use the opposite answer on the first. The two continuing regions retain the decisions under every later refinement.

### C06 · Image refinements and separation

[L522–600](../manuscript/forceable-hod.tex#L522-L600) · Inputs C03, C04, C05, S14 · Used in C07, C08, C43

A leaf can be restricted outside a closed domain or left inside it. In the latter case localization of the map and inverse lets one refine the image to meet an old requirement, then return to an old condition. Avoiding one old path for each old condition prohibits containing it. The leaf union at a limit is the intersection of earlier unions because any one of its points determines a coherent route. Each leaf is relatively clopen. Thus successive thinning of two image fronts leaves at most one opposite neighbor per side. An input leaf in both roles has at most two neighbors. Injectivity excludes at most one point per previously chosen neighbor and disjoint cylinders enforce the inequalities. On the same leaf resolve the closed coincidence set. Repetition after any divergence handles distinct routes. New generators act locally on basic pieces by equal-rank clopenness. This closes the induction of C04, including disjointness on opposite children in the model building the table.

### C07 · Transfer, cones and recovery of a history, Lemma 2.1(i)–(ii)

[L309–336](../manuscript/forceable-hod.tex#L309-L336), [L601–637](../manuscript/forceable-hod.tex#L601-L637) · Inputs C04, C05, C06, S06, S07, S14 · Used in C08, C09, C11, C28, C33, C34, C35, C37, C38, C43, C44, C47

Ordinal-sequence agreement through length $\kappa$ puts each bounded history and short list of tree codes in $B$. Map graphs are old sets of pairs of trees, restricted to the current history in $M$. Each density witness is already on a bounded history. Two conditions have seed refinements at a common later rank, so their dense cones are isomorphic. Opposite sentences with checked parameters are impossible by S07. For each old tree, including one from the opposite child, it is dense either to be contained in the tree or to have stem outside. If both children accepted the generic path, directedness would give a common condition having a path already in $B$. This contradicts C06 without using upward absoluteness of disjoint closed sets. Basic restrictions avoid any old path and give all bounded initial segments in $B$.

### C08 · Chain condition and minimal decoding, Lemma 2.1(iii)

[L638–677](../manuscript/forceable-hod.tex#L638-L677) · Inputs C05, C06, C07, S02, S06, S07, S09, S12 · Used in C12, C30, C34, C38, C43, C44, C47

Assume the fixed diamond still guesses in $M$. At cofinality $\kappa$ there is no preliminary rank at the guessed stage. Close the coding ordinals under witnesses to predensity and opposite decisions. A correct initial antichain segment stays predense by local refinement and coverage, so the full antichain has size at most $\kappa$. If the name is forced new, every stronger condition has some undecided membership bit. Guesses above each given starting tree put correct decision records densely below it. The path test identifies the chosen side at each recorded split. For an arbitrary ordinal domain the completion has at most $\rho$ membership values by S09. A list of representatives belongs to $M$, so an old representative subset would make the original subset old. Only the segment below the guess is needed, and this segment, with arbitrary ordinal entries, lies in $B$. Its code together with the record is the single permitted old parameter.

### C09 · Rectangles and histories, Definitions 3.1–3.3

[L678–773](../manuscript/forceable-hod.tex#L678-L773) · Inputs C07, S01 · Used in C10, C11, C13, C14, C22, C23, C25, C26, C31, C33, C36, C37, C45

A certificate for the preceding tree must be extended by the next stem. Basic restriction preserves certification and lengthens a stem. At an internal cut the label equation (4) holds literally at the last levels. When a level becomes historical, the same lower entry is a public witness for (3). The anchor puts zero restrictions at all internal cuts. Height zero gives the full rectangle, and at height one the two inputs are distinguished by the zero test. A designation is always nonzero. Node choices use the same well-order whenever the same tree is seen farther up.

### C10 · Pure restoration, Lemma 3.4

[L774–867](../manuscript/forceable-hod.tex#L774-L867) · Inputs C09, S01 · Used in C11, C14, C20, C21, C26

Eventual descent gives the least cutoff in (7). At an internal limit cutoff inclusion of the two cut trees compares their decided inputs, and (4) and temporal descent there move the cutoff earlier, impossible. If the cutoff exceeds the start, failure at its predecessor survives truncation. A forced zero gives the old anchor below that cut and precludes another forced zero earlier. In a remaining gap use the last lower cut and the least node at the new height, then its new label. The adjacent predecessor certificate survives because the new tree at the join is a restriction. All choices agree on truncation. Option (ii) preserves the entire old lower part on each continuing input, a stronger conclusion than eventual descent.

### C11 · Intersections at controlled cuts, Lemma 3.5

[L869–917](../manuscript/forceable-hod.tex#L869-L917) · Inputs C07, C09, C10, S02 · Used in C15, C20, C24, C28

Intervals of control increase. After first control every coordinate in (8) descends literally. The length satisfies $\xi<\kappa_n\le\kappa_i$ for $i\ge n$. The next stems extend all earlier certificates. The supremum of strictly increasing heights is a permissible new height. At an internal cut discard the extra early terms of its decreasing intersection to get precisely the restriction of the higher label. The common anchor completes alignment. Intervening histories survive by end extension. This calculation uses no intersection of arbitrary uncontrolled stages.

### C12 · Successor preparation and coding

[L955–1031](../manuscript/forceable-hod.tex#L955-L1031) · Inputs C02, C08, S02, S03, S07, S08, S09, S12, S13 · Used in C13, C14, C16, C19, C34, C39, C46

At $i+1$ take $\eta=\kappa_i$ and $\lambda=\eta^+$. End extension of short guesses is $<\lambda$-closed. At a closure point of cofinality $\eta$ the guess at that point is still free, and the already decided bits give the required value. At $b+2$ precede this by shooting a club avoiding exactly the selected pieces indexed by $G_b$. They are disjoint from a reserve. For an unselected piece choose a size-$\eta$ hull with that intersection height and closure under shorter sequences. In $\eta$ steps meet the dense sets and force club points cofinal in the height. Append the height itself. This proves distributivity and preservation of all unselected pieces, although the shooting forcing need only be $<\eta$-closed. The following diamond order has unchanged conditions. Nice names for indices use at most $\eta$ choices and give at most $\lambda$ entries. Thus the size induction and the local table at $i$ use the same fixed diamond.

### C13 · Terms, admissibility and order at a cut

[L1032–1153](../manuscript/forceable-hod.tex#L1032-L1153) · Inputs C02, C09, C12, S01, S02, S03, S04, S07 · Used in C14, C15, C16, C17, C20, C22, C25, C26, C41

For each admissible lower tuple define $N_\gamma=L[g]$ from a set code. The sequence agreements put smaller bounded strings and tree sequences in their required models. Evaluate lower terms in the corresponding smaller $N_j$ using set satisfaction. Interpret same-index subterms by recursion on a well-founded expression tree. A value of size $\rho$ is allowed over $H_{\rho^+}$ even though the code has hereditary size at most $\theta$. There are at most $2^\theta$ codes and at most that many earlier functions. The test for a condition quantifies over all admissible tuples through its preceding restrictions in set extensions of $L$. The lower public history may use entries from the whole filter. The test is expressible using set forcing in the ground. Applicability to actual generics is proved later in C16, never assumed in these definitions.

### C14 · Lifts, witnessed comparison and membership

[L1154–1212](../manuscript/forceable-hod.tex#L1154-L1212) · Inputs C09, C10, C12, C13, S06, S07, S08 · Used in C15, C16, C19, C20, C24, C26, C27, C28

Prescribe a stronger prefix, keep successor names and restore at higher cuts with the old frame in both roles. Induction gives membership of the old prefixes in each test. A witness for $\preceq_k$ lies in $G_k$ below both lower prefixes and certifies all the upper comparisons on their indicated tests. Two witnesses have a common strengthening in the filter, so comparisons compose. Any stronger quotient condition can be lifted below a witness, yielding the needed common extension. The same dense argument through a single bounded index gives membership in its projected filter. No admissibility of the actual full tuple is needed for that implication.

### C15 · Mixed lower bounds, Lemma 4.3

[L1213–1299](../manuscript/forceable-hod.tex#L1213-L1299) · Inputs C11, C13, C14, S02, S07 · Used in C16, C19, C20, C24, C28

Use the name for the entire sequence of pairs $(q_j,I_j)$. Choose $r\in G_k$ forcing the support supremum, increasing control intervals, coverage and existence of a witness for each comparison. At $i$ the mixtures need only restrictions and control flags through $i$. They fit since $|\xi|\le\kappa_k<\theta_i$. In every tuple containing $r$, the chosen witnesses apply separately. On its growing interval a cut has strict heights and exact descent from first control onward. Earlier appearances are included by end extension. At the induction step decide the truncated pair on a dense set below $r$ and refine below its chosen prefix. Apply C14 for each index separately. At the end one witness per **full pair** suffices. Control cannot lapse. The new supremum cut, if any, has no earlier entry. This is the corrected form addressed in F05–F06.

### C16 · Sequence agreement, preservation and actual tuples, Proposition 4.1

[L918–953](../manuscript/forceable-hod.tex#L918-L953), [L1301–1367](../manuscript/forceable-hod.tex#L1301-L1367) · Inputs C12, C13, C14, C15, S01, S02, S07, S09 · Used in C17, C19, C20, C22, C36, C41

This is an induction on the last set index. For sequences of length $<\kappa_{k+1}$ decide one entry between successive restorations and use C15 at proper limits and at the final limit. If $k+1$ starts with shooting, factor it out by its distributivity. The later shooting positions have the closure required. At a cut of predecessor size $\theta$, break a function from $\theta$ into $\theta^+$ into segments at cofinally many smaller regulars. Their bounds form one short sequence, already in an earlier bounded extension, and so are bounded together. To recover a sequence of length $\theta$ in the lower-tuple model use least indices of names for its pieces and the same short-list argument. For subsets of $\theta$ the total lists and names give the upper bound $\theta^+$. This proves preservation, agreement and admissibility at the actual tuple after C13–C15. It also gives cofinality of generic heights by pure extension.

### C17 · Small values, Corollary 4.4

[L1369–1384](../manuscript/forceable-hod.tex#L1369-L1384) · Inputs C13, C16, S01, S07 · Used in C20, C21

A member of $H_{\kappa_i}$ can be coded by a pointed relation on a subset of $\theta_i$. Use the segment-name lists from C16 and the small name for the short list of indices. The sum of hereditary sizes of the lists of bounded binary names is at most $\theta_i$. The term evaluates and collapses them, with a default on failure. It gives the right value on the actual tuple. This is an individual representation assertion.

### C18 · A conditional preservation argument for class orders, Proposition 8.3

[L2481–2563](../manuscript/forceable-hod.tex#L2481-L2563) · Inputs S01, S03 · Used in C19, C32, C41

This entry is the general implication used twice. Given the monotone atomic clauses for set names, treat membership in a specified class by its defining pairs. The remaining induction is finite for each fixed formula. If an inclusion is not forced anywhere in a generic, below a negative decision a dense set supplies a pair whose membership in the other name cannot be forced. This gives the negative direction of atomic truth by rank induction. Given pretameness, take simultaneous predense set reductions for decisions of membership and the separating formula, or for nonmembership and positive witnesses to a total relation. A collecting name uses only the chosen set of witnesses. A name containing the potential elements of the union and Separation avoid any class-sized name for common refinements. Set recursion on a name with the generic predicate and least representatives of old names gives Choice. Power Set is separate. This implication uses no property specific to the rectangle forcing.

### C19 · Full and residual preparation

[L1386–1518](../manuscript/forceable-hod.tex#L1386-L1518) · Inputs C12, C14, C15, C16, C18, S03, S04, S07, S08, S09 · Used in C21, C22, C23, C29, C30, C32, C34, C35, C39, C41

In the inaccessible case bounded supports persist for each required sequence by smallness of the earlier order. In the class case take $k$ above the support and large enough for the set of dense requirements with no shooting at $k+1$. Each requirement can be reached with prefix in $G_k$ by lifting and projection density. After the recursion, decide the final condition and existence of the separate comparisons on one lower cone. Antichains deciding individual witnesses yield predense sets by C14. A bounded translation of a name uses **all stronger restrictions** through the old support. Literal lifting verifies the atomic clauses and the bounded truth lemma. Apply C18. Every set appears at a bounded stage. Once its enumeration is short, all future subsets occur there by C16. This gives Power Set, GCH and (10). High stationary codes recover each projected generic. For the residual order, decide the old second entry and lift through its prefix. Bounded projections compute atomic truth and density gives the formula induction for set-valued witnesses. Thus Sections 6–8 can use the residual forcing theorem without using a forcing theorem for rectangles.

### C20 · Simultaneous reading, Lemma 5.1

[L1519–1614](../manuscript/forceable-hod.tex#L1519-L1614) · Inputs C02, C10, C11, C13, C14, C15, C16, C17, S01, S02, S07 · Used in C21

Assign each target cut to a smaller index. At a limit $b$ a single fiber can absorb the boundary cuts of a continuous cofinal decomposition since $\operatorname{cf}b<\theta_b$. Open gaps use smaller endpoints and disjoint ranges apart from the one explicitly counted fiber. At step $k$ the assigned list has length at most $\kappa_k$ and is decided in the quotient to a list in $K_k$. Mix the possible deciding conditions above the frozen prefix. Option (ii) of C10 preserves every higher label through $k$ on continuing inputs. This is why the long recursion is legitimate. At coordinate $a$ only the steps before freezing matter, finitely many if $a$ is finite and at most $|a|+\aleph_0<\kappa_a$ otherwise. At a shooting entry $b+2$ the bound is already below $\kappa_{b+1}$. At a frozen internal cut both the input and its earlier rectangle have stabilized. Otherwise use C11 on the remaining decreasing entries. This proves simultaneous decisions with a fixed prefix.

### C21 · Residual reading, Corollary 5.2

[L1616–1653](../manuscript/forceable-hod.tex#L1616-L1653) · Inputs C10, C17, C19, C20, S01, S07 · Used in C23, C24, C25

Code the bounded family of requested small objects together by a subset of $\kappa_t$, taking $t$ at least their indices and the starting support. By (10) one name from the ground set of nice names suffices after strengthening. Work through a support $d$ that also contains the strengthening. Decode with defaults there and use C20 with the prefix through $n$ fixed. Project the decisions back and restore from the original frame. In particular this does not require a name in the full inaccessible-length forcing to have bounded support.

### C22 · The rectangle order and selected names

[L1655–1717](../manuscript/forceable-hod.tex#L1655-L1717) · Inputs C09, C13, C16, C19, S08 · Used in C23, C27, C28, C30, C31, C32, C33, C47

Conditions use adjacent certificates and a witness (11) at each cut strictly above the start. A basic restriction preserves its own earlier witness and modifies only boundedly many entries below every higher cut. Padding by full trees and keeping a prefix when lifting a stronger tail give literal projections, with stem extension at the boundary. For a selected condition the terminal label on the selected top input, with the top tree restricted to that string, is a set name by bounded evaluation through that top. At every smaller active cut (4) gives the actual label. Selection includes the height-one alternative.

### C23 · Reduction of a request, Lemma 6.1

[L1718–1807](../manuscript/forceable-hod.tex#L1718-L1807) · Inputs C09, C19, C21, C22, S01, S07 · Used in C24, C25, C27

Fix a positive successor $n$ in $K_n$. Use only residual forcing to choose one sequence of witnessing heights and read it simultaneously. Raise the current heights beyond the witnesses. At the new top $b$ the requested tree is full. At each right endpoint $d$ a nonzero path of the requested tree goes through the old witness even if the current height now exceeds its stem length. Temporal descent gives a successor $m$ with (12) on $[m,d)$. If necessary repeat at the largest remaining cut below $m$. Strictly decreasing ordinals prohibit infinitely many such steps. The intervals cover all active cuts and the leftover endpoints and finite successor gaps form a finite set. Each retained tree and its certificate can be read at the next strictly larger cut.

### C24 · The countable auxiliary sequence and its bound

[L1809–1887](../manuscript/forceable-hod.tex#L1809-L1887) · Inputs C11, C14, C15, C21, C23, S07, S14 · Used in C25, C27

Use restoration at **every** previously supported cut above $n$, including cuts above $b$. At an interior cut read the stem prefix, its full length and the zero-tree bit. At an endpoint read the path prefix, an intervening splitting height and a nonzero position. All are small at their own cuts. The countable sequence has length $<\kappa_n$. In C15 fix the first condition $B_0$ and refine below its lower prefix. This yields literal extension of $B_0$ and separative comparisons to all the later stages. The old levels at the endpoint descend exactly on $[n,d)$. The intervening lengths force the interior stems and heights to have the same supremum. Later splits split in all earlier trees. Closure gives a split at the union even in the literal intersection. At endpoints use the designated cofinal splitting heights along the chosen path. Truncation of the endpoint intersection gives (13).

### C25 · Proposed designations and their term sizes

[L1888–2008](../manuscript/forceable-hod.tex#L1888-L2008) · Inputs C09, C13, C21, C23, C24, S01, S02 · Used in C26, C27

In (14) a nonzero union leaves one other nonzero extension. In the full zero case the two-step choice leaves another nonzero continuation. If a later interior input in the same interval is zero, the earlier cut trees are all the old zero anchors. Thus at most one single-step zero exception is needed per interval. The proposed $R$ uses the chosen restriction at each cut, the first side at retained interior successors and the requested trees in the gaps. It is below the request by (12), and at an old controlled cut the request extends the earlier selected rectangle, identifying the exact label to restore. At $i$ the term only uses smaller boundaries, flags, at most $\kappa_n$ alternatives per member of a countable list, and smaller terms. Equation (13) supplies the current piece without the high endpoint or its path. The proposed label and the two exception tests are decidable at $i$ on any admissible tuple.

### C26 · Legality on arbitrary tuples

[L1943–2090](../manuscript/forceable-hod.tex#L1943-L2090) · Inputs C09, C10, C13, C14, C25, S01 · Used in C27

First test the proposed nonzero input, alignment, descent, all preceding designations, and the two controls on exceptional nodes. Failure gives a higher level with no designation. For an ordinary input let $P$ be its preceding label. A collision occurs when all available nodes at the new height are zero or designated. In one interval the third collision is impossible. If the third cut admits its designation, alignment identifies $P$ restricted there with the very old label tested at acceptance, disallowing two earlier collisions. Otherwise the zero continuation is available and the lower prefix is the old anchor. Both earlier collisions would then require single-step zero designations, contrary to the second acceptance test. Finitely many intervals give a last collision whenever one exists. Use its least node and the corresponding new lower label. Above it, or on the full retained suffix if absent, the least ordinary nodes and second-side restrictions commute with truncation by C10. Inclusion in the comparison tree gives exact restoration at the join. The ordinary and designated stems differ at unboundedly many successor indices by the third test. This establishes legality including rejected proposals without using a generic through the proposed condition.

### C27 · Success in the residual extension, completion of Lemma 6.1

[L1718–1743](../manuscript/forceable-hod.tex#L1718-L1743), [L2092–2110](../manuscript/forceable-hod.tex#L2092-L2110) · Inputs C14, C22, C23, C24, C25, C26, S06 · Used in C28, C29

Lift the now legal restriction through any remaining support. The separative comparisons give all earlier decisions to any residual generic containing the lift. For the whole set-indexed family a purported failure could be strengthened to decide the offending index, contradicting the corresponding individual comparison. By induction on cuts the proposed earlier part is $R$ restricted there. C25 proves the exception tests and the opposite immediate sides give the final separation. Hence every intended designation is accepted and the resulting selected name is below the request. The first application omits the old comparison only. Restoration in part (i) is universal on tested tuples. Parts (ii) and (iii) are forced assertions on the residual generic.

### C28 · Joint lower bounds, Lemma 7.1

[L2112–2238](../manuscript/forceable-hod.tex#L2112-L2238) · Inputs C07, C11, C14, C15, C22, C27, S01, S02, S07 · Used in C29, C30, C48

Choose each new selected top above the preceding **entire support** and the intervening move. For a limit $\xi<\kappa_n$, force all of (15) in one lower condition, including equality of the two suprema. Decide individual response data with their selected cuts, support bounds and cases. Each internal cut becomes permanently controlled. Apply C15 there. The supremum $b_*$ has no earlier entry, so a new height-one label is available. At most $\kappa_n$ possible restrictions and types per stage and $|\xi|<\kappa_n$ stages fit in hereditary size $\theta_{b_*}$. Failures of the rectangle or alignment tests on other tuples give the anchor. On the actual tuple the decreasing coordinates have literal intersections, including an empty initial certificate at a formerly top coordinate. C11 identifies every controlled prefix, so the actual label passes. At a final stage a common strengthening with the original first coordinate suffices if literal extension is required. No bound at $\kappa_n$ is asserted.

### C29 · Distributivity and hits, Proposition 7.2

[L2240–2279](../manuscript/forceable-hod.tex#L2240-L2279) · Inputs C19, C27, C28, S06, S07 · Used in C34, C37, C41, C47

For a uniformly definable family of length $\xi<\kappa_n$, choose one pair witnessing membership in the next dense open class at each stage by residual truth. Openness transfers each such decision to the last rectangle. Refine the final preparation coordinate below the original one by separative comparison. This proves density in the preparation and hence the assertion in $K$. A single C27 response yields arbitrarily high designations and one rectangle with nonzero stems at a prescribed bounded collection of cuts. The construction may decide a new preparation entry at a limit. It does not produce a strategy in a quotient with that entry fixed.

### C30 · Short prefixes and the stopping lemma, Lemma 8.1

[L2280–2403](../manuscript/forceable-hod.tex#L2280-L2403) · Inputs C02, C08, C19, C22, C28, S01, S02, S09 · Used in C32, C41

For $m=k+1>n$, $\lambda=\kappa_m$, the common prefix alphabet $A$ has at most $\lambda$ entries and is the same in $K_m$ and $K$. At a fixed $y\in{}^\lambda2$ in $K_m$, thin to a common part below $k$ and use C08 in $K_m$ on the last tree. This proves $\lambda$-cc of $R(y)$. In $K_m$, if the residual pair process never stops, $\lambda$ many decided strings along it give one $y$ there. Regularity picks one demand with $\lambda$ records. A common stronger prefix for two of its entries would have a bounded certificate along $y$. A single sufficiently late stage would make it attachable, contradicting the later entry's continuation test. No final bound at $\lambda$ is used. When the process stops the selected tail extends every witness tail. Failure of predensity would supply precisely another continuation after deciding the offending prefix. All witness names form a set. Taking $m$ large enough gives pretameness without yet invoking forcing for rectangles.

### C31 · Atomic forcing for rectangles, Lemma 8.2

[L2405–2479](../manuscript/forceable-hod.tex#L2405-L2479) · Inputs C09, C22, S01, S03 · Used in C32, C41

A predicate represented by a set of prefixes through $k$ remains so after complement and set-indexed combinations, on a common enlarged bound. Existence of a stronger condition satisfying the predicate requires just the next tree. A certifying node in that tree lets one attach the chosen prefix by a basic restriction, with only bounded changes at higher cuts. Conversely any witness supplies that node. This codes both atomic clauses on the set of subname pairs. Passing from membership to equality and from inclusion to membership strictly lowers the decreasingly sorted pair of ranks. The calculation is uniform in the start index and avoids a truth predicate for proper classes.

### C32 · The full forcing theorem and Power Set

[L2481–2612](../manuscript/forceable-hod.tex#L2481-L2612) · Inputs C18, C19, C22, C30, C31, S01, S03 · Used in C33, C34, C40, C41

Now apply C18 to the rectangle order. For subsets of a fixed $\mu$ use a **single** successor $m$ with $\mu<\kappa_m$ and a fixed alphabet for every name. In a reduction whose stronger condition is in the filter, a recorded witness belongs to the filter exactly when its prefix is extended there. For the reverse implication take a common refinement with that stronger condition, using the simultaneous tail inequality of C30. Thus every subset is the evaluation of some old subset of $\mu\times A$ against one set of prefixes $J$. The image of that old power set exists by Replacement. Projected filters are tested by padding. Restrict their class membership to the set of conditions occurring in each old name. This gives the required uniform interpretation of all the $U_i$ and Separation and Collection in the expanded language.

### C33 · Set quotients, Lemma 9.1

[L2613–2696](../manuscript/forceable-hod.tex#L2613-L2696) · Inputs C07, C09, C22, C32, S01, S07, S08 · Used in C34, C35, C36, C37, C38, C41, C47, C48

For $n<m$ the upper path at $m$ tests a set of old prefixes. The endpoint is a bounded certificate at a successor or a bounded label that eventually extends the prefix at a cut. In either case decide the old prefix and a witnessing length, then restrict the tail tree through a node of that length. Attachment follows from the decided data. This lifts each name of a dense subset to a dense requirement on the original order. Two members witnessing the inequalities in (16) have a common refinement, giving the converse there. For each old set name the tail filter restricted to its set of conditions is in $U_m$. That restriction and the prefix filter suffice to evaluate the name, so $U_n=U_m[H_m^n]$. The one-coordinate quotient is precisely the local forcing.

### C34 · Short sequences, chains and stationary tests, Proposition 9.2

[L2697–2774](../manuscript/forceable-hod.tex#L2697-L2774) · Inputs C07, C08, C12, C19, C29, C32, C33, S02, S09, S13 · Used in C35, C36, C38, C39, C46, C47

At a successor start decide each entry of a short sequence using C29. At a cut first apply this at its successor, then use only the closure part of C07 to descend one step. At zero there are only finite lengths. At $i+1$ the table model is $K_{i+1}$ and the comparison model is $U_{i+1}$. The fixed diamond persists into $U_{i+2}$ by subset agreement, then into $U_{i+1}$ by closure. Thus C08 is available at $i$. Thinning to a common prefix proves the full successor quotient chain condition. This gives regularity there and preserves the stationary tests after the one closed step at the coding cardinal. At a cut $m$ first start high enough below $m$ to have $\operatorname{cf}m<\kappa_{n'}$. Each segment of a prospective cofinal map from $\theta_m$ to $\kappa_m$ has a short old covering list by the successor quotient chain condition. The list of the actual bounds is short at $n'$ and old. The remaining forcing has size at most $\kappa_{n'}$. This proves regularity without assuming a chain condition at a limit endpoint.

### C35 · Old records, GCH and rank segments, Proposition 9.3

[L2776–2856](../manuscript/forceable-hod.tex#L2776-L2856) · Inputs C02, C07, C19, C33, C34, S01, S02, S03, S07, S09 · Used in C36, C38, C39, C40, C41, C45, C46

For $\mu<\kappa_m$ and successor $m$, antichains in $U_m$ deciding membership use in total fewer than $\kappa_m$ old entries. Their positive records are in $K$ by (17), even when the endpoint test uses a new path. For regular $\tau$ this gives at most $(\tau^+)^\tau$ records. For singular $\theta_b$ start at $n<b$ above the cofinality in the sense $\operatorname{cf} b<\kappa_n$. One filter $H_b^n$ evaluates all smaller records by prefix inequalities. Least successful indices form a short old list. There are at most $\theta_b^+$ such lists, and the remaining set forcing of size $<\theta_b$ preserves the bound by nice names. The same covering argument bounds functions into $\Lambda$ in the set case. Hence $\Lambda$ is still inaccessible. Quotient names for a fixed rank and the cone isomorphisms have rank below $\Lambda$ by induction. Use C07 inside the rank segment to obtain (19), without assuming that the HOD of a rank segment is the restriction of the ambient HOD.

### C36 · Boolean intersections and intersections of models, Lemma 9.4

[L2857–2926](../manuscript/forceable-hod.tex#L2857-L2926) · Inputs C09, C16, C33, C34, C35, S01, S06, S08 · Used in C37, C39, C40, C42, C45, C48

In $U_m$ the least upper projection to a tail algebra is represented by literal restriction. Given $p,q$, a later label along $x_m$ eventually extends both. It is old since the needed string is bounded. Join its suffix at a sufficiently late successor to the prefix of $q$. The predecessor certificate survives and public witnesses suffice at intermediate cuts. This proves the join of projections of $p$ is one, so the complete tail algebras have trivial intersection. For a common ordinal set choose names along a cofinal sequence by their least indices in an upper well-order. The list of indices is in $K$ by (17), making the list of names available in $U_m$. The Boolean limsup is in every tail algebra and has the actual membership bit by S06. Triviality now gives a set in $U_m$. Rank induction via a well-order from $U_m$ handles arbitrary sets. The all-ordinal intersection is $K^*$ by using a tail above each ordinal domain. The short-list step is indispensable.

### C37 · Recovering a limit path

[L2927–2976](../manuscript/forceable-hod.tex#L2927-L2976) · Inputs C07, C09, C29, C33, C36, S01, S14 · Used in C38, C49

A later label along the actual upper path gives a dense set of prefix conditions eventually below any given such label. Thus the lower paths eventually follow it. C29 simultaneously supplies the first nonzero positions at all cuts in a bounded interval as one old set, and separately supplies cofinally many hits at each cut. In increasing height order, a possible hit with matching previous outcomes is decided by (20). A miss with the same past has incompatible stems unboundedly often and cannot satisfy (20). The union of hits gives the entire upper path. At successors use C07. This is a bounded recursion with parameters in $K^*$, even when the interval begins above zero.

### C38 · Filter test and two-sided degrees, Lemma 10.1 and Proposition 10.2

[L2978–3034](../manuscript/forceable-hod.tex#L2978-L3034) · Inputs C07, C08, C33, C34, C35, C37, S01, S04 · Used in C40, C45, C46

At a successor the last tree is in the local filter by (2), and the earlier restriction passes the boundary test at the actual next path. At a cut use eventual descent of a filter condition from the endpoint witness and split at a sufficiently late successor. Combine the two projected memberships by directedness in the original filter. This proves the converse of the path test for prefixes. Thus the old record of C35 for an ordinal subset can be evaluated from the recovered paths and one code in $K^*$. A pointed code treats arbitrary sets. For a new ordinal set over $U_{n+1}$, C08 decodes $x_n$ with old data in $K_{n+1}$. In the rank case all representative indices are below the given ordinal $<\Lambda$, and the distinguishing subset is also new over the ambient upper model since its rank is below $\Lambda$.

### C39 · The mantle and its persistence, Proposition 10.3

[L3036–3091](../manuscript/forceable-hod.tex#L3036-L3091) · Inputs C12, C19, C34, C35, C36, S01, S04, S09, S13 · Used in C40, C42, C45, C46

For any ground presentation take a sufficiently high coding cardinal above its forcing size. This cardinal is regular in the ground because it is regular in the extension. Stationarity agrees across the presentation and with $K$ by C34. The constructible index of the order, the enumeration and paired family suffices to recover $G_b$ in that ground, even in the rank case by S04. The projected generics then evaluate sufficient constructible names to put all of $K^*$ hereditarily in its HOD. For a further set extension raise the coding cardinal above both sizes. Every ground thus contains $K^*$, and C36 gives the reverse mantle inclusion. Each high path is new with every proper prefix old. A forcing smaller than its regular length would give one condition deciding cofinally many exact prefixes, recovering that path in the ground. Hence $K^*$ cannot itself be a ground.

### C40 · Theorem A, Corollary 10.4 and the uniform enumeration

[L111–127](../manuscript/forceable-hod.tex#L111-L127), [L3093–3154](../manuscript/forceable-hod.tex#L3093-L3154) · Inputs C01, C32, C35, C36, C38, C39, S01, S04, S05, S07, S10 · Used in C41, C42, C45, C46, C49

Apply C01 with $K^*$. The set or uniformly interpreted family has the required Separation and Collection. Every ground is an $X_i$ and its HOD is strictly smaller. The old parameters of C38 are OD by C39, so $x_i$ witnesses the upper bound on $\tau(X_i)$. A smaller hereditary parameter is old by (17) and would make the ground its own HOD. Likewise a forcing of size $<\kappa_i$ has an ordinal presentation whose relation is old and OD. A single condition forcing an ordinal definition would recover $x_i$ by the forcing relation in $X_i$, impossible. Therefore $\tau(X_i)=\kappa_i$ distinguishes all the grounds in the uniform formula of S10. Each ground satisfies GCH by C35. The explicit T1 forcing is checked separately in C46.

### C41 · Relative consistency, §10.4

[L3156–3270](../manuscript/forceable-hod.tex#L3156-L3270) · Inputs C13, C16, C18, C19, C29, C30, C31, C32, C33, C40, C35, S03, S04, S07, S10 · Used in C45, C46, C49

For each fixed finite target take the finite subformula closure needed in the projected models, with the index a variable. Atomic forcing uses a fixed set recursion. Separation and Collection add one uniform family of dense requirements per instance. C30 uses only residual preparation truth. C19 in turn uses the bounded forcing theorem and the conditional preservation argument of C18. The bounded system uses one set induction in $L$. S10 is used for fixed statements, including presentation of each ground and a formula for the checked source in its set extensions. In the latter, membership is forced by dense equality to a checked name. No variable truth predicate for a proper class occurs. Reflect the resulting finite list in the constructible source. Use ambient set generics for the orders defined over the reflected structure and then its name extension. Only name values are used, with boundedness of supports internal to those structures. All projected worlds are obtained from the same prepared model. This avoids reflecting an infinite chain of theories. A putative contradiction uses a finite fragment and Boolean interpretation transfers it back. The argument is schematic and informal. The separate first-inaccessible proof uses only set forcing and C35.

### C42 · Generic HOD with a parameter, Proposition 10.5 and Corollary 10.6

[L3271–3348](../manuscript/forceable-hod.tex#L3271-L3348) · Inputs C36, C39, C40, A1, A2, A3, A6, S05, S06, S07, S08, S10, S15, S16 · Used in C49

To bound generic $\mathrm{HOD}_a$ by a ground containing $a$, absorb that ground's presentation by a larger homogeneous collapse. Conversely absorb any given forcing from $V$ into a further collapse. The resulting $\mathrm{HOD}_a^N$ lies in $V$ and in $\mathrm{HOD}_a^{V[J]}$, by homogeneity over the two models and ordinal definability of the collapse over the latter. A1–A3 give that $\mathrm{HOD}^N$ is a ground of $N$. S10 twice gives that $\mathrm{HOD}_a^N$ is a ground of $V$ containing $a$. This proves the general equality independent of the tower. Only the corollary uses C36, C39 and C40. Its two cases exhaust ordinal sets by continuity, and $a=x_i$ realizes $X_i$.

### C43 · Appendix A, continuous records and simultaneous separation

[L3351–3441](../manuscript/forceable-hod.tex#L3351-L3441) · Inputs C03, C04, C05, C06, C07, C08, S01, S07, S12, S14 · Used in C44, C45

Pad a name for a new subset of $\kappa$ with fixed zeros to $\kappa^+$. Every recorded splitting decision for that task is below $\kappa$. Following the choices gives a total continuous map, with the queried bound allowed to depend on the input. For any two syntactically valid records, the two fixed-point sets are closed and the restrictions of the two maps are inverse homeomorphisms. The extra diamond tag schedules one pair of distinct histories and their record indices at a time. The auxiliary composites have closed domains and ranges. Thin the two image fronts as in C06 using only basic restrictions on their separate inputs. The comparisons add no generator between histories. They impose at most $\kappa$ more recurring tasks and preserve every invariant used by the original local lemma.

### C44 · Appendix A, uniqueness of the history

[L3442–3471](../manuscript/forceable-hod.tex#L3442-L3471) · Inputs C07, C08, C43, S06, S07, S12, S14 · Used in C45

If a second history in $M$ gives a generic path $y$ in $M[x]$, recover $x=d(y)$ by a record from the first forcing. Now $x$ belongs to $M[y]$ and is new over $M$, so the reverse record $y=e(x)$ exists. A correct tagged guess in $M$ sees both histories and indices beyond their disagreement. Take marked trees from the two filters and a first-filter condition forcing the two displayed assertions about $x$. On any old path of that condition a discrepancy would be witnessed on bounded data by pointwise continuity and a basic restriction would force it. At least one old path exists by perfectness. This contradicts separation on an old path, without claiming absoluteness of disjointness for new paths.

### C45 · Theorem B, exact iterates

[L129–139](../manuscript/forceable-hod.tex#L129-L139), [L3471–3500](../manuscript/forceable-hod.tex#L3471-L3500) · Inputs C09, C35, C36, C38, C39, C40, C41, C43, C44, S05, S08, S10 · Used in C49

The modified tables meet the same size, closure and local-map requirements, so C09–C41 apply with that choice. Inside $X_i$ the largest proper ground is $X_{i+1}$ by composition and the classification. The union of the uniformly defined proper grounds defines it without a parameter. The fixed table is hereditarily OD in $X_i$. Genericity over the defined upper model is tested on set-sized dense sets. C44 singles out $x_{i+1}$, whose recovery property puts every member of $X_{i+1}$ in $\mathrm{HOD}^{X_i}$. The other inclusion is (19). In the rank version all relevant dense sets have rank below $\Lambda$. In the fragment proof these are additional fixed formulas and the extra table tag. C36 supplies all limit stages. There is no claim of exact equality for the unmodified local table.

### C46 · Appendix B, least forcing size and the explicit witness

[L3502–3629](../manuscript/forceable-hod.tex#L3502-L3629) · Inputs C12, C34, C35, C38, C39, C40, C41, S02, S03, S05, S07, S09, S12, S13, S15 · Used in C49

The lower bound is C40 for $i>0$ and S15 for $i=0$. At $\kappa=\max(\aleph_1,\kappa_i)$ prepare the disjoint stationary pieces in $K^*$. Their survival uses agreement at the next tail, closure at $\kappa$ and, at the real coordinate, the additional ccc step. Conditions are countable closed bounded sets with two tests per indexed pair, each relevant only above the tested ordinal. GCH gives exactly $\kappa$ conditions by the upper bound and singleton successors. For a piece forced to be unselected first decide the relevant bit, then take a countable hull with supremum in that piece. The union of a descending sequence in the hull with that supremum appended passes the only new test and meets the named club. This proves both directions of the code. A fixed unselected piece handles countably many dense sets. At $\kappa=\aleph_1$ size and absence of new countable sequences give all preservation assertions, including GCH by nice-name counting. C39 makes the list OD in the extension. Both $x_i$ and the generic club are recovered, so all old sets, the filter of initial segments and every name value are OD. For larger $\kappa$ the proper initial segments of the club are countable and no cofinality-preservation assertion is made.

### C47 · Appendix C, Proposition C.1

[L3631–3682](../manuscript/forceable-hod.tex#L3631-L3682) · Inputs C05, C07, C08, C22, C29, C33, C34, S07, S12 · Final conclusion

Lift the dense hit requirement to a rectangle with the specified local tree attached to a certifying tail and project to that tail. Genericity supplies the strengthening in the upper filter. For bit $\xi$ ask also for a hit above $\xi+1$. The two answer families have dense union. Each tree admits opposite answers at its first split by extending the two sides to meet the hit requirement. At a prescribed split the first child already fixes all bits through the length of the split, so the decision index obtained inside it is strictly larger. Both sides now have a bounded prescribed later hit. On a path take the union of any bounded list of earlier hits, or the empty node. Its first extending split gives two bounds, whose maximum bounds the next hit. The bound depends on the list.

### C48 · Appendix C, Proposition C.2

[L3684–3717](../manuscript/forceable-hod.tex#L3684-L3717) · Inputs C28, C33, C36, S06, S08 · Final conclusion

At a cut of countable cofinality take a cofinal sequence of complete tail algebras in the quotient over $U_m$. Each is atomless by basic splitting. The intersection is trivial by C36. From two positive current elements take disjoint positive refinements of their upper projections, splitting the common part when necessary. The least upper projection property permits refining the two plays on opposite sides of a tail element. Positive bounds for both plays would respectively lie below the limsup and its complement. This contradicts triviality. C28 can choose a new preparation level, so its construction is outside the scope of the prohibited fixed-quotient strategy.

### C49 · Consistency question, title and abstract

[L53–77](../manuscript/forceable-hod.tex#L53-L77), [L79–163](../manuscript/forceable-hod.tex#L79-L163), [L3093–3154](../manuscript/forceable-hod.tex#L3093-L3154), [L3271–3285](../manuscript/forceable-hod.tex#L3271-L3285) · Inputs C37, C40, C41, C42, C45, C46, A1, A2, A3, A4, A5, S04, S10, S11, S16, S17, S18 · Final conclusion

C40 and C41 give the real parameter, classification, continuous descending tower and GCH of Theorem A. C46 supplies the set forcing of size $\aleph_1$ and all advertised preservation properties at the top. This proves T1 in the sense of a proposed countermodel to the implication and a positive consistency answer to Question 20. The implication holds in $L$ by its definable well-order and the convention allowing the trivial ground. C45 gives the stronger model announced in the abstract, with C37 explaining recovery at a limit from each lower tail using the prepared data. Theorem B is in addition to what is needed for the negative implication. A1–A5 justify the introductory equivalences independently. C42 covers the separate generic-HOD comparison. No assertion of external certification follows.
