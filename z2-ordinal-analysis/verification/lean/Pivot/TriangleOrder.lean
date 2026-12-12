import TrianglePeaks

/-! Strict reachability is transitive. Under a two-vertex seed,
every surviving position has a smaller maximum entry. -/
namespace FiniteCopy.Triangle
variable {A B C : Triangle} {q h : Nat} {u v : List Nat}

theorem Play.append (p : A.Play u B) (w : B.Play v C) : A.Play (u++v) C := by
  induction p with
  | nil => exact w
  | cons d _ ih => exact .cons d (ih w)

theorem Below.trans {X Y Z : Option Triangle} (d : Below X Y) (s : Below Y Z) :
    Below X Z := by
  cases Z with
  | none => exact False.elim s
  | some C =>
    cases Y with
    | none => exact False.elim d
    | some B =>
      cases X with
      | none => trivial
      | some A =>
        obtain ⟨u,p,n⟩ := d
        obtain ⟨v,w,t⟩ := s
        exact ⟨_,w.append p,by simp [t]⟩

theorem Move.below (d : A.Move q B) : Below (some B) (some A) :=
  ⟨[q],.cons d (.nil _),by simp⟩

theorem Play.height (p : A.Play u B) : B.height ≤ A.height := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons s _ ih => exact Nat.le_trans ih s.height

theorem Move.after_seed (d : (uniform (h+1) 1).Move q A) : A.Height h := by
  cases d with
  | del =>
    intro x y l r
    change y ≤ 0 at r
    omega
  | copy p d _dig =>
    rename_i a k
    change a < 1 at p
    have z : a=0 := by omega
    subst a
    change k < h+1 at d
    intro x y l r
    simp only [repeatAt,uniform,Graph.Local,Graph.block,Nat.sub_zero,Nat.not_lt_zero,
      Nat.div_one,false_or,if_neg (Nat.ne_of_lt l),cap]
    exact Nat.le_trans (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _))
      (Nat.le_of_lt_succ d)

theorem after_seed (d : Below (some A) (some (uniform (h+1) 1))) : A.height ≤ h := by
  obtain ⟨_,p,n⟩ := d
  cases p with
  | nil => contradiction
  | cons e q => exact Nat.le_trans q.height (height_iff.mpr e.after_seed)

end FiniteCopy.Triangle
