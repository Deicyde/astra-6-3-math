import PivotWidthStack

/-! Keeping the number of rows fixed, one extra vertex implements
diagonal iteration of the clock from the preceding clique. -/
namespace FiniteCopy.Width
open Graph

variable {h b x t : Nat} {f : Nat → Nat}

/-- The digit x produces x+1 copies on the second physical row. -/
def first (b x : Nat) : Action := ⟨0,2,x,(b+1)*x+b⟩

theorem first_valid (high : 2 ≤ h) (pos : 0 < x) :
    (first b x).Valid (clique h (b+1)) := by
  have m : 0 < (b+1)*x := Nat.mul_pos (by omega) pos
  refine ⟨show 0 < 2 by decide,clique_edge.mpr ⟨Nat.zero_lt_succ _,Nat.le_refl _,high⟩,pos,?_,?_⟩
  · change b+1 ≤ (b+1)*x+b
    omega
  change (b+1)*x+b+1 ≤ b+1+(b+1-0)*x
  rw [Nat.sub_zero]
  omega

theorem first_block (high : 2 ≤ h) (b x : Nat) :
    Block ((first b x).result (clique h (b+1))) h b ((b+1)*x) 0 := by
  let G := clique h (b+1)
  have ab : 0 < G.last := Nat.zero_lt_succ _
  constructor
  · intro j u v e
    simp only [Nat.zero_add]
    obtain ⟨l,w,z⟩ := clique_edge.mp e
    exact (copy_prefix ab (t := (b+1)*x+b) (by omega : v ≤ _) (show v < b+1 by omega)
      (r := 2)).mpr (clique_edge.mpr ⟨l,by omega,z⟩)
  intro i l
  rw [Nat.zero_add]
  have hi : b+1 ≤ b+(i+1) := by omega
  have no : ¬ Local 0 G.last 0 (b+(i+1)) := by
    have ge := Nat.div_pos hi (Nat.zero_lt_succ b)
    change ¬ Local 0 (b+1) 0 (b+(i+1))
    simp only [Local,block,Nat.sub_zero,Nat.zero_div]
    omega
  refine (copy_cross (G := G) (t := (b+1)*x+b) (r := 2) no).mpr
    ⟨by omega,by omega,by decide,?_,?_⟩
  · rw [old_fixed ab ab]
    exact clique_edge.mpr ⟨ab,Nat.le_refl _,by omega⟩
  have n := old_lt ab (b+(i+1))
  rcases Nat.eq_zero_or_pos (old 0 G.last (b+(i+1))) with e|p
  · exact .inl e
  exact .inr (clique_edge.mpr ⟨p,Nat.le_of_lt n,by omega⟩)

/-- Finite inequality with any supplied time at which the larger clique is empty. -/
theorem deadline (high : 2 ≤ h) (pos : 0 < x) (d : widthEmpty h (b+1) x t) :
    cost h b ((b+1)*x) (x+1) ≤ x+t := by
  have m : Meter (clique h (b+1)) h x (x+t-x) :=
    ⟨clique_forest _ _,clique_height _ _, by rw [Nat.add_sub_cancel_left];exact widthSafe.mpr d⟩
  have step := m.action (first_valid high pos) (Nat.le_refl _)
  rw [Nat.sub_sub] at step
  have l : ((first b x).result (clique h (b+1))).last = 0+(b+(b+1)*x) := by
    change (b+1)*x+b = _
    omega
  exact (pay h b ((b+1)*x) step (Nat.zero_lt_succ _) l (first_block high b x)).1

theorem diagonal (high : 2 ≤ h) (pos : 0 < x) (b : Nat) :
    cost h b ((b+1)*x) (x+1) ≤ widthClock h (b+1) x :=
  deadline high pos (widthDone _ _ _)

theorem dominates (high : 2 ≤ h) (pr : PR (widthTime h b) f) :
    ∃ N, ∀ x, N ≤ x → f x < widthTime h (b+1) x := by
  have lower : PR (widthClock h b) (widthTime h b) := by
    apply (Built.sub (PR.refl (widthClock h b)) (PR.input (widthClock h b))).congr
    intro z
    simp only [widthClock,id]
    omega
  have goal : PR (widthClock h b) (fun x => x+f x+1) :=
    Built.succ (Built.add (PR.input _) (lower.trans pr))
  have g := widthGrowing h b
  obtain ⟨k,d⟩ := Built.pays g goal
  refine ⟨k+1,?_⟩
  intro x l
  have pos : 0 < x := by omega
  have q : x ≤ (b+1)*x := by rw [Nat.succ_mul];omega
  have small : Bounded original x x := by rintro v (e : v = id);rw [e];exact Nat.le_refl _
  have z := (d.raise g (by omega : k ≤ (b+1)*x)) pos x small
  have goal' : x + f x + 1 ≤ x + widthTime h (b+1) x :=
    Nat.le_trans (Nat.le_trans z ((g.iter _).mono (Nat.le_succ x))) (diagonal high pos b)
  omega

theorem separation (high : 2 ≤ h) (b : Nat) :
    ¬PR (widthTime h b) (widthTime h (b+1)) := by
  intro c
  obtain ⟨n,l⟩ := dominates high c
  exact Nat.lt_irrefl _ (l n (Nat.le_refl n))

end FiniteCopy.Width

#print axioms FiniteCopy.Width.diagonal
#print axioms FiniteCopy.Width.dominates
#print axioms FiniteCopy.Width.separation
