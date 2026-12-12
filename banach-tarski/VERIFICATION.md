# BT verification inventory

**BT-V1 · Author check, 12 December 2026.** References to lines below
are to [the release source](five-piece-banach-tarski.tex),
SHA-256 `cff022502b1bda3469b11a0457bfb5e5632cb67aceecf86437f69f16da119371`. The four sections begin on the correspondingly
numbered [PDF](five-piece-banach-tarski.pdf) pages.
[Project BT-T1](PROJECT.md) fixes the scope. [Findings](FINDINGS.md)
and [release checks](RELEASE.md) complete the inventory.

## Dependency summary

| Announced claim | Location | Justification |
| --- | --- | --- |
| Five pieces from any given free ultrafilter | Title, abstract, §1 Theorem 1 and (1) | BT-01 through BT-10 construct them and verify both target partitions. |
| Fractional parts implement the conjugation | Abstract, §1 and §2 (3)–(4) | BT-01 through BT-04. The relation holds separately at each fixed input. |
| Four caps and a shift suffice without orbit representatives | Abstract and §1 (2) | BT-05 through BT-10. The point reserved for the second center is specified before the construction. |
| Optimality including reflections | Abstract, §1 and §4 | BT-11 through BT-13 use only ZF. The historical references S-R and S-TW identify the method. |
| Other centers, radii and separated copies | §1, lines 73–77 | BT-14 transfers both directions of the result. |

No cited theorem is a mathematical premise of the implication. The
source checks below concern the history, attribution and conventions.
The following checks also give the elementary facts used implicitly.

## Arithmetic and conjugation

**BT-01. Parameters and scalars.** §1, lines 49–59 and 88–99. §2, lines
104–106 and 152–160. In the reals $1<\sqrt3<2$ by squaring. Thus
$0<a<1$, $d>0$, $c>3$ and $0<b<c$. The rotation block has orthonormal
columns and determinant $a^2+d=1$. The explanatory hyperbolic cosine
has parameter $\log(c+b)$ since $(c+b)^{-1}=c-b$. Nothing depends on
choosing an angle. If $\sqrt3=m/n$ in lowest terms, $m^2=3n^2$ forces
$3\mid m$ by squares modulo 3, then $3\mid n$. Thus $1,\sqrt3$ are
rationally independent. The conjugation on their rational span preserves
products by $r^2=3$, squares to the identity, and gives inverses by
division of the conjugate by the nonzero rational norm for nonzero
elements. This supplies precisely the field map used in BT-03 and BT-04.

**BT-02. Limits in ZF.** §2, lines 108–114 and 126–135. §3, lines
217–228. Real completeness here can be realized by Dedekind cuts.
A nonempty bounded collection of cuts has supremum their union.
The embedded integers are cofinal, so taking the least integer strictly
above a real and subtracting one defines its floor. Nonnegative square
roots are the suprema of nonnegative rationals whose squares are at most
the given value, by the density of rational numbers and the square
identity. For a bounded sequence use the first positive integer bounding
its absolute values, and start with the interval of that radius. Each
halving uses the left interval when possible. The union of the two
preimages contains a filter member, so otherwise the right preimage
belongs to the ultrafilter. The supremum of the lower endpoints lies in
every interval, and lengths tend to zero. Every neighborhood of the
result therefore has large preimage. Two different limits would have
disjoint such preimages. Finitely many coordinates converge jointly by
finite intersection. Closed sets contain these limits, and a continuous
map preserves them by the neighborhood definition. Agreement on a
filter member suffices. The complement of every finite set is large
by freeness and the ultrafilter dichotomy.

**BT-03. Lemma 2.** §2, lines 116–150. Apply BT-02 to the two possible
carry values. Exactly one carry class is large, so its integer value is
the limit of the carries and cancels upon centering, even if a limit of
fractional parts equals 1. This proves additivity for fixed inputs and
also after applying $t\mapsto rt$. Zero maps to zero. Additive inverses
and finite repeated sums give integer homogeneity modulo $\mathcal U$.
For $m/q$ with $q>0$, clear $q$ on that same finite calculation.
The identity $D_n(rt)=_{\mathcal U}3e_n(t)-r e_n(rt)=-rD_n(t)$
then gives the full conjugated scalar formula by addition. If $D_n(t)=0$,
the pair of floors is fixed uniquely if it exists, by BT-01. For either
sign of $t\ne0$, fixing the first floor confines $n$ to a bounded real
interval. This proves the finite exception statement independently of
the algebraic identities.

**BT-04. Matrix identity.** §2, lines 152–180, equation (4).
The second input in the ordered plane is $x_3/\sqrt d$. The two
outputs in these coordinates are $a x_i-d(x_3/\sqrt d)$ and
$x_i+a(x_3/\sqrt d)$. Only $a,-d,1$ enter BT-03. In particular
$\sigma(-d)=c^2-1=b^2$. Conjugating the resulting block by
$\operatorname{diag}(1,b)$ gives off-diagonal entries $b^2/b$ and
$b$. The unused coordinate is unchanged. One nonzero original coordinate
suffices for eventual nonvanishing of $W_n$ by BT-03. For any fixed
$x$ and $i$ only finitely many large sets are intersected. No joint
exceptional set indexed by all real inputs is used.

## Disk, caps and partition

**BT-05. The disk action.** §3, lines 185–194. By BT-01,
$c^2-b^2=1$. Expansion shows $Q(L_iw)=Q(w)$ and the inverse uses
$-b$. For $\|v\|\le1$, the last coordinate of $L_i(v,1)$ is at least
$c-b>0$. Dividing by it gives a continuous map with $Q(T_i v,1)\le0$,
with equality on the circle. Applying the inverse matrix and dividing
again recovers $v$. In particular both transformations are bijections.

**BT-06. Lemma 3.** §3, lines 195–215. If $Q(w)\le0$ then $z\ne0$
since the zero vector is excluded. Multiplying $(u/z,1)$ by either
sign of $z$ gives the same projection formula. If $Q(w)>0$, then
$u\ne0$. With $Ju=(-u_2,u_1)$ the two possible endpoints are

$$
v=\frac{zu\ \pm\sqrt{\|u\|^2-z^2}\,Ju}{\|u\|^2}.
$$

Only the plus sign has positive determinant. Polarizing the preserved
quadratic form in BT-05 preserves the equation $u\cdot v=z$ after the
projective rescaling. For $i=1$ the coefficient of $b$ in the numerator
of the transformed determinant is
$zv_2-u_2=v_1(u_1v_2-u_2v_1)$. For $i=2$ it is
$u_1-zv_1=v_2(u_1v_2-u_2v_1)$. The coefficient of $c$ is
$\det(u,v)$ in both cases. The denominator $c+bv_i$ cancels exactly.
This verifies the sign and uniqueness for both maps.

**BT-07. The intertwining map.** §3, lines 217–228, equation (5).
For each nonzero $x$, BT-04 gives a large set on which the identity
holds with both vectors nonzero. Apply BT-06 there, then BT-02 and
continuity of $T_i$ from BT-05. The bounded sequence lies in the closed
disk, including the prescribed zero replacement. Continuity of the
projection at a limit of the $W_n$ is unnecessary. On the third axis
the projected value is zero, in particular for the specified $p$.

**BT-08. Exact boundaries.** §3, lines 270–284. By BT-01,
$0<\tau<1$ and $2\tau^2=2(c-1)/(c+1)>1$. Opposite caps on one axis
are disjoint by their inequalities. Membership on distinct axes would
force squared norm above 1. For $s<t$ in $[-1,1]$ the difference of
the transformed coordinates at $t,s$ is
$(t-s)/[(bt+c)(bs+c)]>0$. At $-\tau$ the denominator equals 1
and the numerator equals $\tau$. Hence the whole negative cap maps
onto the complement of the positive cap, including the chord, using
surjectivity in BT-05. By BT-07 and invariance of $X$ under $R_i$,
the same complement relation holds for the inverse images and the
rotation. This proves (2) without any surjectivity assumption on $\Phi$.
The four disjoint sets all miss $p$.

**BT-09. Absorption and coverage.** §4, lines 289–309, equation (6).
Since $Y,N_1$ both avoid $P_1$, (2) sends each of them into $N_1$
under $R_1^{-1}$. Thus $R_1^{-1}E\subseteq N_1$ is disjoint from
$Y$, and by its definition $E=Y\mathbin{\dot\cup}R_1^{-1}E$.
The operation transfers precisely $R_1^{-1}E$ from $N_1$ and adds
$Y$ and the original center to the first piece together with $P_1$.
It leaves the second pair and $p$ untouched. Bijectivity yields
$R_1A_2=(X\setminus P_1)\setminus E=B\setminus A_1$.
The second pair gives $X$ and the remaining translation supplies
exactly its missing center.

**BT-10. Nonemptiness and definability.** §4, lines 309–316.
The original center is in $A_1$ and $p\notin E$. Thus $R_1^{-1}p$
belongs to $A_2$. Also $R_2^{-1}p\in B_2$ since $p\notin P_2$,
and $R_2p\in B_1$ since $p\notin N_2$. The fifth piece is a singleton.
All definitions in BT-01 through BT-09 are unique from the input.
Recursion on natural numbers, Replacement, Separation and Union give
the sequences, inverse images and iterated union. At no point must one
pick one element from each of a collection of orbits.

## Lower bound and transport

**BT-11. Rigid motions.** §4, lines 319–326. For an ambient isometry
$g$, put $h(x)=g(x)-g(0)$. Inner products are determined by the three
distances between $0,x,y$, so $h$ preserves them. The three $h(e_i)$
form an orthonormal basis and the coefficients of $h(x)$ in that basis
are $x_i$. Thus $h$ is orthogonal and surjective. In particular a motion
fixing the origin preserves each centered sphere and maps hemispheres to
hemispheres. A translated unit ball centered at $v\ne0$ cannot be contained
in the original ball. Take $v+t v/\|v\|$ with $0<t<1$ and
$t+\|v\|>1$. A single piece producing one copy would therefore be all
of $B$ by taking the inverse motion. With at most four pieces each copy
must consequently have exactly two. If all four motions fixed the center,
both copies would need the same original point.

**BT-12. Uniform sphere.** §4, lines 327–337. For the finitely many
moving centers let $\delta>0$ be the least displacement. For example
take $\rho=\sqrt{1-\min(1,\delta^2)/2}$. This is strictly between 0
and 1 and works for every moving center at once. Expanding the squared
distance on the indicated closed hemisphere gives the strict exclusion
even for closed balls. Two nonzero normals have a common perpendicular
in three dimensions. Use their cross product if nonzero, otherwise cross
the first with a coordinate vector not parallel to it, then scale to
length $\rho$. This point is in both closed hemispheres. Two moving
centers would miss it. Once the fourth moves, the third fixes zero
and its piece contains the whole inverse image of the fourth's missed
hemisphere.

**BT-13. Four pieces are impossible.** §4, lines 334–345. The first
pair has its source traces in the complementary open hemisphere. No
closed hemisphere can be contained there by BT-12. Applying BT-12
to this pair precludes both two movers and one mover. Both motions fix
the center and, by BT-11, no off-sphere points can move onto the sphere.
The traces would have to cover it by two open hemispheres. A common
perpendicular as in BT-12 is missed. The proof uses no determinant
restriction and applies to either ball convention.

**BT-14. Scaling and separation.** §1, lines 73–77. The map
$x\mapsto z+Rx$ multiplies distances by the positive number $R$,
so conjugation in either direction preserves isometries, disjointness
and counts. Translating the second target and all motions destined
for it is reversible. At center separation 5 every cross-distance is
at least $5-1-1=3$, exceeding the diameter 2 of the source, so even an
unlabelled placement at that separation cannot split an image between
the targets. No claim about pieces straddling more closely spaced
unlabelled targets is needed.

## Sources and applications

Examined on 12 December 2026. The published statements were compared with
the applications and the relevant proof conventions. The consulted journal
and publisher records and a search for corrections to these statements
identified no applicable erratum.

* **S-BT.** S. Banach and A. Tarski, [Sur la décomposition des ensembles
  de points en parties respectivement congruentes](https://doi.org/10.4064/fm-6-1-244-277),
  *Fundamenta Mathematicae* 6 (1924), 244–277. Read the [printed text,
  p. 244](https://matwbn.icm.edu.pl/ksiazki/fm/fm6/fm6127.pdf#page=1),
  introductory definition and first main assertion. Its finite
  equidecomposability concerns bounded sets with interior in dimensions
  at least three. A ball and two separated congruent balls in dimension
  three qualify. At separation 5 no image piece meets both by BT-14.
  This supports the first historical sentence of §1 only.
* **S-R.** R. M. Robinson, [On the decomposition of spheres](https://doi.org/10.4064/fm-34-1-246-260),
  *Fundamenta Mathematicae* 34 (1947), 246–260. Read the journal scan,
  [§1, p. 246](https://matwbn.icm.edu.pl/ksiazki/fm/fm34/fm34125.pdf#page=1)
  and [§6, pp. 256–258](https://matwbn.icm.edu.pl/ksiazki/fm/fm34/fm34125.pdf#page=6).
  The solid sphere there is the closed ball. The construction uses groups
  of two and three pieces with a singleton. The obstruction admits
  orientation reversal. This checks the optimal count attributed in §1
  and the geometric argument credited in §4. BT-12 uses an interior
  sphere to include the open ball. The historical construction supplies
  no choice principle here.
* **S-TW.** G. Tomkowicz and S. Wagon, [The Banach–Tarski Paradox](https://doi.org/10.1017/CBO9781107337145),
  Cambridge University Press, second edition, 2016, Encyclopedia of
  Mathematics and its Applications 163, ISBN 9781107042599.
  Compared publisher metadata and the [second-edition text, §5.2,
  Theorem 5.7 and first proof paragraphs, pp. 66–67](https://home.agh.edu.pl/~rudol/Paradoxes/OLD/Banach-Tarski%20Paradox.pdf#page=84).
  The theorem is marked AC. The closed-hemisphere obstruction in its
  proof is the method credited in §4. BT-11 through BT-13 give the full
  proof needed here. The existence half is proved separately in BT-01
  through BT-10.
* **S-K.** M. Katz, [MathOverflow 506055](https://mathoverflow.net/questions/506055/is-ultrafilter-lemma-over-n-sufficient-for-banach-tarski),
  question of 18 December 2025 and answers of E. Glazer (19 December)
  and P. Larson (23 December), as displayed on inspection. The question
  concerns an ultrafilter extension principle. Both replies discuss the
  weaker hypothesis of one nonprincipal ultrafilter. §1 attributes that
  formulation to the replies. The discussion is historical evidence only.

**BT-V2 · Final consistency check.** Read in order, BT-01 through BT-10
supply both equations in Theorem 1 with the same ultrafilter, the same
rotations, the same singleton and one source partition. BT-11 through
BT-14 give the lower bound and changes of placement. This accounts for
the title, abstract and all assertions of Theorem 1. There is no separate
corollary depending on a stronger choice principle. See [BT-C1 through
BT-C3](RELEASE.md) for the nonmathematical reproduction checks.
