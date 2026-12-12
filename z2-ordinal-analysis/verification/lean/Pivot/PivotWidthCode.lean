import PivotWidthJump

/-! Uniform computation of the fixed-width clock below a given time bound
and the exact hierarchy of primitive recursion at one fixed height. -/
namespace FiniteCopy
open Graph

def Numeric.widthRun (h b x : Nat) : Nat → Nat
  | 0 => pack h (clique h b)
  | t+1 => step h (widthRun h b x t) (x+t)

theorem Numeric.widthCorrect (h b x t : Nat) :
    Represents h (widthRun h b x t) (Matrix.play (widthStart h b) (linear x t)) := by
  induction t with
  | zero => exact .pack (clique_forest _ _) (clique_height _ _) (widthExact _ _)
  | succ t ih =>
    rw [widthRun,linear_snoc,Matrix.play_append]
    exact ih.advance _

theorem Numeric.widthIff (h b x t : Nat) :
    widthRun h b x t = 0 ↔ widthTime h b x ≤ t :=
  (widthCorrect h b x t).empty.trans FiniteCopy.widthIff.symm

variable {X : Type} {V : Inputs X} {f : Nat → Nat} {a u r d : X → Nat}
  {b c h : Nat}

theorem Built.widthRun (l : Built f V a) (p : Built f V u) (k : Built f V r)
    (t : Built f V d) : Built f V (fun z => Numeric.widthRun (a z) (u z) (r z) (d z)) := by
  have s := (Presented.clique l p).pack l
  apply (Built.loop s (l.up.step Built.prev (k.up.add Built.index)) t).congr
  intro z
  induction d z with
  | zero => rfl
  | succ n ih =>
    rw [foldNum,Numeric.widthRun]
    exact congrArg (fun v => Numeric.step (a z) v (r z + n)) ih

theorem Built.widthTime (l : Built f V a) (p : Built f V u) (k : Built f V r)
    (t : Built f V d) (lim : ∀ z, FiniteCopy.widthTime (a z) (u z) (r z) ≤ d z) :
    Built f V (fun z => FiniteCopy.widthTime (a z) (u z) (r z)) := by
  have test := t.scan (fun z i => Numeric.widthRun (a z) (u z) (r z) i ≠ 0)
    ((l.up.widthRun p.up k.up Built.index.succ).eq .zero).not
  apply test.succ.congr
  intro z
  have pos := width_pos (a z) (u z) (r z)
  have cap := lim z
  have iff (i : Nat) : Numeric.widthRun (a z) (u z) (r z) i ≠ 0 ↔
      i < FiniteCopy.widthTime (a z) (u z) (r z) := by
    rw [ne_eq,Numeric.widthIff]
    omega
  have e := scan_max (P := fun i => Numeric.widthRun (a z) (u z) (r z) i ≠ 0)
    (by omega : FiniteCopy.widthTime (a z) (u z) (r z)-1 ≤ d z)
    ((iff _).mpr (by omega)) (fun i _ q => by have := (iff i).mp q;omega)
  rw [e]
  omega

theorem Width.inclusion (h : Nat) (le : b ≤ c) : PR (widthTime h c) (widthTime h b) :=
  Built.widthTime (.const h) (.const b) (PR.input _) (PR.refl _)
    (fun _ => width_mono (Nat.le_refl _) le (Nat.le_refl _))

theorem Width.order (high : 2 ≤ h) : PR (widthTime h c) (widthTime h b) ↔ b ≤ c := by
  refine ⟨?_,inclusion h⟩
  intro p
  exact Nat.le_of_not_gt (fun l => (separation high c) (p.trans (inclusion h l)))

theorem Width.diagonal_dominates (high : 2 ≤ h) (q : PR (widthTime h b) f) :
    ∃ n, ∀ x, n ≤ x → f x < duration (h+1) x := by
  obtain ⟨n,r⟩ := dominates high q
  refine ⟨max n (b+1),?_⟩
  intro x l
  rw [width_seed]
  exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (r x (by omega))
    (width_mono (Nat.le_refl _) (by omega) (Nat.le_succ _)))

theorem Width.diagonal_outside (high : 2 ≤ h) (b : Nat) :
    ¬PR (widthTime h b) (duration (h+1)) := by
  intro q
  obtain ⟨n,l⟩ := diagonal_dominates high q
  exact Nat.lt_irrefl _ (l n (Nat.le_refl _))

end FiniteCopy

#print axioms FiniteCopy.Numeric.widthIff
#print axioms FiniteCopy.Width.order
#print axioms FiniteCopy.Width.diagonal_dominates
#print axioms FiniteCopy.Width.diagonal_outside
