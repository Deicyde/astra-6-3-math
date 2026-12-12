import PivotPatterns

/-! An elementary closure for finite patterns. Taking an increasing
sequence ensures that every finite set of pins enters at one stage. -/
namespace FiniteCopy.Ranks
noncomputable section

def stage (h : Nat) (F : Rel) (t : Tree) : Nat → Tree
  | 0 => t
  | n+1 => grow h F (stage h F t n)

def limit (h : Nat) (F : Rel) (t : Tree) : Level := .tree (.node (stage h F t))

variable {h n m s : Nat} {F : Rel} {t : Tree} {u : Word} {x : Level}

theorem stage_next (h : Nat) (F : Rel) (t : Tree) (n : Nat) :
    Level.tree (stage h F t n) ◁ .tree (stage h F t (n+1)) := grow_old _ _ _

theorem stage_limit (h : Nat) (F : Rel) (t : Tree) (n : Nat) :
    Level.tree (stage h F t n) ◁ limit h F t := Tree.child _ _

theorem stage_weaken (a : x ◁ .tree (stage h F t n)) (le : n ≤ m) :
    x ◁ .tree (stage h F t m) := by
  induction le with
  | refl => exact a
  | step _ ih => exact ih.trans (stage_next _ _ _ _)

theorem limit_stage (a : x ◁ limit h F t) : ∃ n, x ◁ .tree (stage h F t n) := by
  cases x with
  | top => exact False.elim a
  | tree y =>
    change y.Below (.node (stage h F t)) at a
    rw [Tree.Below] at a
    obtain ⟨n,rfl|lt⟩ := a
    · exact ⟨n+1,stage_next _ _ _ _⟩
    exact ⟨n,lt⟩

theorem pin_stage (h : Nat) (F : Rel) (t : Tree) (u : Word) (n : Nat) :
    ∃ m, ∀ i, i < n → u i ◁ limit h F t → u i ◁ .tree (stage h F t m) := by
  induction n with
  | zero => exact ⟨0,fun _ e => False.elim (Nat.not_lt_zero _ e)⟩
  | succ n ih =>
    obtain ⟨m,old⟩ := ih
    by_cases a : u n ◁ limit h F t
    · obtain ⟨k,lt⟩ := limit_stage a
      refine ⟨max m k,?_⟩
      intro i l b
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|low
      · exact stage_weaken lt (Nat.le_max_right _ _)
      exact stage_weaken (old i low b) (Nat.le_max_left _ _)
    refine ⟨m,?_⟩
    intro i l b
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|low
    · exact (a b).elim
    exact old i low b

theorem limit_spec (h : Nat) (F : Rel) (t : Tree) (hu : Under n u .top) :
    ∃ v, Under n v (limit h F t) ∧ Fixes n u v (limit h F t) ∧
      Internal h F n u v ∧ Boundary (h+1) F n u v .top .top := by
  obtain ⟨m,pins⟩ := pin_stage h F t u n
  obtain ⟨v,hv,p,g,b⟩ := grow_spec h F (stage h F t m) hu
  exact ⟨v,fun i li => (hv i li).trans (stage_limit h F t (m+1)),
    fun i li l => p i li (pins i li l),g,b⟩

def anchor (h : Nat) (t : Tree) := limit h (Row h) t

theorem anchor_lt (h : Nat) (t : Tree) : anchor h t ◁ .top := trivial

theorem lt_anchor (h : Nat) (t : Tree) : Level.tree t ◁ anchor h t :=
  stage_limit h (Row h) t 0

/-- The point obtained by closure carries all the rows of the seed.
In fact it carries one further boundary row. -/
theorem anchor_row (t : Tree) (le : s ≤ h+1) : Row h s (anchor h t) .top := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    refine row_iff.mpr ⟨anchor_lt _ _,?_⟩
    intro _ n u hu
    obtain ⟨v,hv,p,g,b⟩ := limit_spec h (Row h) t hu
    refine ⟨v,hv,p,g,?_⟩
    intro i li k lk e
    have low := Nat.lt_of_lt_of_le lk le
    exact (b i li k low e).restrict (hv i li) (anchor_lt _ _)
      (fun j l => ih j (Nat.lt_trans l lk) (by omega))

end
end FiniteCopy.Ranks
