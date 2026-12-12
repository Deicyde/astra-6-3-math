import TriangleLift

/-! Free copying stated in nonnegative integer entries only. The only
meaningful coordinates are x < y ≤ last. Index zero is the first vertex. -/
namespace FiniteCopy

structure Triangle where
  last : Nat
  cell : Nat → Nat → Nat

namespace Triangle

def uniform (h b : Nat) : Triangle := ⟨b, fun _ _ => h⟩

def drop (A : Triangle) : Triangle := ⟨A.last-1,A.cell⟩

def cap (A : Triangle) (a k x y : Nat) : Nat :=
  min (min k (A.cell x A.last)) (if y = a then k else A.cell a y)

def repeatAt (A : Triangle) (a k q : Nat) : Triangle :=
  let b := A.last
  ⟨b + (b-a)*q - 1,fun x y =>
    let i := Graph.old a b x
    let j := Graph.old a b y
    if Graph.Local a b x y then A.cell i j else A.cap a k i j⟩

inductive Move (A : Triangle) (q : Nat) : Triangle → Prop where
  | del (p : 0 < A.last) : Move A q A.drop
  | copy {a k : Nat} (p : a < A.last) (d : k < A.cell a A.last) (l : 0 < q) :
      Move A q (A.repeatAt a k q)

inductive Play : Triangle → List Nat → Triangle → Prop where
  | nil (A : Triangle) : Play A [] A
  | cons {A B C : Triangle} {q : Nat} {u : List Nat} :
      Move A q B → Play B u C → Play A (q::u) C

def Height (A : Triangle) (h : Nat) :=
  ∀ ⦃x y⦄, x < y → y ≤ A.last → A.cell x y ≤ h

def AtLeast (A : Triangle) (h : Nat) := ∃ x y, x < y ∧ y ≤ A.last ∧ h ≤ A.cell x y

def FitsIn (A B : Triangle) (f : Nat → Nat) :=
  Graph.Rising A.last f ∧ f A.last ≤ B.last ∧
  ∀ ⦃x y⦄, x < y → y ≤ A.last → A.cell x y ≤ B.cell (f x) (f y)

def view (A : Triangle) : Graph := ⟨A.last,fun j x y => decide (j ≤ A.cell x y)⟩

variable {A B C : Triangle} {x y j k a q h b : Nat} {u : List Nat} {f : Nat → Nat}

@[simp] theorem edge :
    A.view.Edge j x y ↔ x < y ∧ y ≤ A.last ∧ j ≤ A.cell x y := by
  simp only [Graph.Edge,view,decide_eq_true_eq]

@[simp] theorem uniform_view (h b : Nat) : (uniform h b).view = Graph.clique h b := rfl

theorem Height.bound (m : A.Height h) : A.view.Height h := by
  intro j x y e
  obtain ⟨l,r,z⟩ := edge.mp e
  exact Nat.le_trans z (m l r)

theorem view_height (m : A.view.Height h) : A.Height h := by
  intro x y l r
  exact m (edge.mpr ⟨l,r,Nat.le_refl _⟩)

theorem FitsIn.inside (z : A.FitsIn B f) : A.view.Inside B.view f := by
  refine ⟨z.1,z.2.1,?_⟩
  intro j x y e
  obtain ⟨l,r,w⟩ := edge.mp e
  exact edge.mpr ⟨z.1.lt l r,Nat.le_trans (z.1.le r (Nat.le_refl _)) z.2.1,
    Nat.le_trans w (z.2.2 l r)⟩

theorem fitsIn (z : A.view.Inside B.view f) : A.FitsIn B f :=
  ⟨z.order,z.lim,fun _ _ l r => (edge.mp (z.keep (edge.mpr ⟨l,r,Nat.le_refl _⟩))).2.2⟩

theorem AtLeast.fits (p : A.AtLeast h) : (Graph.seed h).Subword A.view := by
  obtain ⟨x,y,l,r,e⟩ := p
  let f := fun i : Nat => if i = 0 then x else y
  have v : (uniform h 1).FitsIn A f := by
    refine ⟨⟨?_⟩,r,?_⟩
    · intro i j u b
      change j ≤ 1 at b
      rw [show i=0 by omega,show j=1 by omega]
      exact l
    intro i j u b
    change j ≤ 1 at b
    rw [show i=0 by omega,show j=1 by omega]
    exact e
  exact ⟨_,v.inside⟩

theorem cap_iff (p : a ≤ y) (xb : x < A.last) (yb : y < A.last) :
    j ≤ A.cap a k x y ↔ j < k+1 ∧ A.view.Edge j x A.last ∧ A.view.Over j a y := by
  rw [cap,Nat.le_min,Nat.le_min,Graph.Over,edge,edge]
  split <;> omega

theorem view_repeat (p : a < A.last) (k q : Nat) :
    (A.repeatAt a k q).view.Same
       (A.view.copy a (k+1) (A.repeatAt a k q).last) := by
  refine ⟨rfl,?_⟩
  intro j x y
  by_cases loc : Graph.Local a A.last x y
  · rw [Graph.copy_local (G:=A.view) loc,edge,edge]
    apply and_congr_right
    intro lt
    simp only [view,repeatAt,if_pos loc,loc.old_lt p lt,Nat.le_of_lt (Graph.old_lt p y),true_and]
  rw [Graph.copy_cross (G:=A.view) loc,edge]
  apply and_congr_right
  intro lt
  apply and_congr_right
  intro _
  simp only [repeatAt,if_neg loc]
  exact cap_iff (Graph.old_ge (Graph.outside_right loc lt) A.last)
    (Graph.old_lt p x) (Graph.old_lt p y)

theorem Move.free (m : A.Move q B) : A.view.Free q B.view := by
  cases m with
  | del p =>
    exact .drop (show A.last-1+1=A.last by omega) (Graph.truncate_initial A.view (Nat.sub_le _ _))
  | copy p d l =>
    rename_i a k
    refine .copy (Nat.zero_lt_succ k) (edge.mpr ⟨p,Nat.le_refl _,d⟩) l ?_ (view_repeat p k q)
    change A.last+(A.last-a)*q-1+1=A.last+(A.last-a)*q
    omega

theorem Play.walk (m : A.Play u B) : A.view.Walk u B.view := by
  induction m with
  | nil => exact .nil _
  | cons d _ ih => exact .cons d.free ih

end Triangle
end FiniteCopy
