import PivotCopies
import PivotRoute

/-! Representation of a finite graph on a well-founded relation. Neither
nesting nor the interval or forest conditions are needed for termination. -/
namespace FiniteCopy
open Graph Ranks

def Graph.Ordered (G : Graph) := ∀ ⦃x y⦄, x < y → y ≤ G.last → G.Edge 0 x y

structure Adorn (h : Nat) (G : Graph) (u : Word) : Prop where
  height : G.Height h
  order : G.Ordered
  rows : ∀ ⦃j x y⦄, G.Edge j x y → Row h j (u x) (u y)

variable {G F : Graph} {u v : Word} {h r a b c x y j t : Nat}

theorem Graph.Ordered.copy (z : G.Ordered) (ab : a < G.last) (pos : 0 < r) (t : Nat) :
    (G.copy a r t).Ordered := by
  intro x y xy l
  by_cases loc : Local a G.last x y
  · exact (copy_local loc).mpr
      ⟨xy,l,z (loc.old_lt ab xy) (Nat.le_of_lt (old_lt ab _))⟩
  refine (copy_cross loc).mpr ⟨xy,l,pos,z (old_lt ab _) (Nat.le_refl _),?_⟩
  rcases Nat.eq_or_lt_of_le (old_ge (outside_right loc xy) G.last) with eq|lt
  · exact .inl eq.symm
  exact .inr (z lt (Nat.le_of_lt (old_lt ab _)))

theorem Adorn.before (d : Adorn h G u) (xy : x < y) (yb : y ≤ G.last) : u x ◁ u y :=
  (d.rows (d.order xy yb)).before

theorem Adorn.initial (d : Adorn h G u) (e : F.Initial G) : Adorn h F u where
  height _ _ _ p := d.height ((e.agree _ _ _ p.le_last).mp p)
  order _ _ xy l := (e.agree _ _ _ l).mpr (d.order xy (Nat.le_trans l e.length))
  rows _ _ _ p := d.rows ((e.agree _ _ _ p.le_last).mp p)

theorem Graph.Same.initial (p : F.Same G) : F.Initial G :=
  ⟨Nat.le_of_eq p.last, fun j x y _ => p.edges j x y⟩

theorem Adorn.cut (d : Adorn h G u) (pos : 0 < r) (edge : G.Edge r a G.last) :
    Ranks.Cut h r a G.last u :=
  ⟨edge.lt,pos,Nat.le_succ_of_le (d.height edge),fun _ l => d.before l (Nat.le_refl _),
    d.rows edge⟩

def placeLabels (a b : Nat) (C : Nat → Word) : Word :=
  fun x => C (block a b x) (old a b x)

theorem Adorn.sameBlock (d : Adorn h G u) (ab : a < G.last)
    {C : Nat → Word}
    (valid : ∀ i, i ≤ block a G.last t → Block h r a G.last u (C i))
    (loc : Local a G.last x y) (xy : x < y) (l : y ≤ t) :
    placeLabels a G.last C x = C (block a G.last y) (old a G.last x) := by
  unfold placeLabels
  rcases loc with xa|eq
  · have xb := Nat.lt_trans xa ab
    rw [old_fixed ab xb]
    have pin := d.before xa (Nat.le_of_lt ab)
    rw [(valid _ (block_mono _ _ (Nat.le_trans (Nat.le_of_lt xy) l))).fixed _ xb pin,
        (valid _ (block_mono _ _ l)).fixed _ xb pin]
  rw [eq]

/-- An arbitrary copy and any truncation through t reduce the final
label. This includes copies longer than any prescribed finite bound. -/
theorem Adorn.copy (d : Adorn h G u) (pos : 0 < r) (edge : G.Edge r a G.last) (t : Nat) :
    ∃ v, Adorn h (G.copy a r t) v ∧ v t ◁ u G.last := by
  have ab := edge.lt
  obtain ⟨C,valid,cross⟩ := (d.cut pos edge).copies (block a G.last t)
  let v := placeLabels a G.last C
  refine ⟨v,⟨d.height.copy _ _ _,d.order.copy ab pos t,?_⟩,
    ((valid _ (Nat.le_refl _)).under _ (old_lt ab t)).trans (d.rows edge).before⟩
  intro j x y e
  have xy := e.lt
  have l : y ≤ t := e.le_last
  have right := valid _ (block_mono a G.last l)
  by_cases loc : Local a G.last x y
  · obtain ⟨_,_,oldEdge⟩ := (copy_local loc).mp e
    unfold v
    rw [d.sameBlock ab valid loc xy l]
    exact right.rows _ (old_lt ab _) _ (old_lt ab _) j (d.height oldEdge) (d.rows oldEdge)
  obtain ⟨_,_,jr,link,over⟩ := (copy_cross loc).mp e
  have lt : block a G.last x < block a G.last y :=
    Nat.lt_of_le_of_ne (block_mono _ _ (Nat.le_of_lt xy)) (fun q => loc (.inr q))
  have between := cross _ _ lt (block_mono _ _ l) _ (old_lt ab x) j jr (d.rows link)
  change Row h j (v x) (C (block a G.last y) (old a G.last y))
  rcases over with eq|inside
  · rw [eq]; exact between
  exact between.trans (right.rows a ab _ (old_lt ab y) j (d.height inside) (d.rows inside))

theorem Adorn.native (d : Adorn h G u) (e : G.Native j F) :
    ∃ v, Adorn h F v ∧ v F.last ◁ u G.last := by
  cases e with
  | expand top _ _ eq =>
    obtain ⟨v,b,drop⟩ := d.copy top.pos top.edge F.last
    exact ⟨v,b.initial eq.initial,drop⟩
  | delete sz e =>
    exact ⟨u,d.initial e,d.before (by omega) (Nat.le_refl _)⟩

theorem seed_rep (h : Nat) : ∃ u, Adorn h (seed h) u := by
  refine ⟨fun i => if i = 0 then anchor h .tip else .top,
    clique_height _ _, (fun _ _ p q => (clique_forest h 1).zero p q), ?_⟩
  intro j x y e
  obtain ⟨xy,l,b⟩ := clique_edge.mp e
  rw [show x = 0 from by omega,show y = 1 from by omega]
  exact anchor_row _ (Nat.le_succ_of_le b)

end FiniteCopy
