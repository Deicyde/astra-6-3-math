import TriangleOrder
import Mathlib.SetTheory.Ordinal.Rank

/-! The strict accessibility rank of integer triangles, including
the empty state. Every order preserving weak increase of entries is
rank nondecreasing. The spectrum at each positive height is an entire
interval between adjacent two-vertex seed ranks. -/
namespace FiniteCopy.Triangle
open Ordinal
noncomputable section

local instance : IsWellFounded (Option Triangle) Below := ⟨wellFounded⟩

def level : Option Triangle → Ordinal.{0} := IsWellFounded.rank Below
def rank (A : Triangle) := level (some A)
def boundary (h : Nat) := rank (uniform (h+1) 1)

variable {X Y : Option Triangle} {A B : Triangle} {x y t q h b : Nat} {o : Ordinal.{0}}
  {f : Nat → Nat}

theorem lower (d : Below X Y) : level X < level Y :=
  IsWellFounded.rank_lt_of_rel d

theorem level_le (z : ∀ X, Below X Y → level X < o) : level Y ≤ o := by
  rw [level,IsWellFounded.rank_eq]
  apply Ordinal.iSup_le
  exact fun s => Order.succ_le_iff.mpr (z _ s.2)

@[simp] theorem empty : level none = 0 :=
  le_antisymm (level_le (fun _ e => False.elim e)) zero_le

theorem positive (A : Triangle) : 0 < A.rank := by
  rw [←empty]
  exact lower (X:=none) (Y:=some A) trivial

theorem FitsIn.le (v : A.FitsIn B f) : A.rank ≤ B.rank := by
  suffices ∀ X, ∀ A : Triangle, some A = X →
      ∀ B g, A.FitsIn B g → A.rank ≤ B.rank from this _ _ rfl _ _ v
  intro X
  induction X using wellFounded.induction with
  | h X ih =>
    intro D e C g p
    subst X
    apply level_le
    rintro (_|F) l
    · rw [empty]; exact positive C
    obtain ⟨T,k,z,a⟩ := p.simulate l
    exact lt_of_le_of_lt (ih _ l F rfl T k a) (lower z)

theorem level_range (l : o < level X) : ∃ Y, Below Y X ∧ level Y = o := by
  induction X using wellFounded.induction with
  | h X ih =>
    have d : ∃ Y, Below Y X ∧ o ≤ level Y := by
      by_contra! no
      exact (not_le_of_gt l) (level_le no)
    obtain ⟨Y,z,b⟩ := d
    rcases b.eq_or_lt with e|e
    · exact ⟨Y,z,e.symm⟩
    obtain ⟨Z,k,r⟩ := ih _ z e
    exact ⟨Z,k.trans z,r⟩

theorem box_strict (h b : Nat) : (uniform h b).rank < boundary h := by
  have d := (native_clique h b).free.shorter
  obtain ⟨T,p,z⟩ := view_below (A:=uniform (h+1) 1) d
  have w : (uniform h b).FitsIn T id := fitsIn z.symm.initial.inside
  exact lt_of_le_of_lt w.le (lower p)

theorem Height.lt (v : A.Height h) : A.rank < boundary h :=
  lt_of_le_of_lt (v.upper (Nat.le_refl _)).le (box_strict _ _)

theorem AtLeast.le (v : A.AtLeast (h+1)) : boundary h ≤ A.rank :=
  v.lower.choose_spec.le

theorem height_cut : A.height ≤ h ↔ A.rank < boundary h := by
  constructor
  · exact fun e => (height_iff.mp e).lt
  intro l
  by_contra! gt
  have p := maximal (A:=A) (by omega)
  obtain ⟨x,y,z,r,e⟩ := p
  exact (not_le_of_gt l) (AtLeast.le (A:=A) ⟨x,y,z,r,by omega⟩)

theorem height_exact : A.height = h+1 ↔ boundary h ≤ A.rank ∧ A.rank < boundary (h+1) := by
  rw [←height_cut,←not_lt,←height_cut]
  omega

theorem spectrum (h : Nat) (o : Ordinal.{0}) :
    (∃ A : Triangle, A.height=h+1 ∧ A.rank=o) ↔ boundary h ≤ o ∧ o < boundary (h+1) := by
  constructor
  · rintro ⟨A,e,rfl⟩
    exact height_exact.mp e
  rintro ⟨l,u⟩
  obtain ⟨Y,_,e⟩ := level_range (X:=some (uniform (h+1+1) 1)) u
  cases Y with
  | none =>
    rw [empty] at e
    exact ((not_le_of_gt (positive (uniform (h+1) 1))) (l.trans_eq e.symm)).elim
  | some A =>
    have eq : A.rank=o := e
    exact ⟨A,height_exact.mpr (eq.symm ▸ (show boundary h ≤ o ∧ o < boundary (h+1)
      from ⟨l,u⟩)),eq⟩

end
end FiniteCopy.Triangle
