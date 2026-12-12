import ProofPathLinear

/-! A bounded test for the order used in the local classical cut conversions. -/
namespace FiniteCopy.CutOrder
open Tree

def check : Nat → Tree → Tree → Bool
  | 0, _, _ => false
  | _+1, _, stop => false
  | _+1, stop, join .. => true
  | n+1, join j c d, join i a b =>
    let v := join j c d
    let u := join i a b
    decide (v = a) || decide (v = b) ||
    check n v a || check n v b ||
    (decide (j < i) && check n c u && check n d u) ||
    (decide (j = i) && check n c a && check n d u) ||
    (decide (j = i) && decide (c = a) && check n d b)

theorem clauses (j i : Nat) (c d a b : Tree) :
    ((((((join j c d = a ∨ join j c d = b) ∨
    Below (join j c d) a) ∨ Below (join j c d) b) ∨
    (j < i ∧ Below c (join i a b)) ∧ Below d (join i a b)) ∨
    (j = i ∧ Below c a) ∧ Below d (join i a b)) ∨
    (j = i ∧ c = a) ∧ Below d b) ↔ Below (join j c d) (join i a b) := by
  constructor
  · rintro ((((((e|e)|h)|h)|⟨⟨l,h⟩,k⟩)|⟨⟨rfl,h⟩,k⟩)|⟨⟨rfl,rfl⟩,k⟩)
    · subst a;exact .left
    · subst b;exact .right
    · exact .underLeft h
    · exact .underRight h
    · exact .lower l h k
    · exact .first h k
    · exact .second k
  intro h
  cases h with
  | left => exact .inl (.inl (.inl (.inl (.inl (.inl rfl)))))
  | right => exact .inl (.inl (.inl (.inl (.inl (.inr rfl)))))
  | underLeft l => exact .inl (.inl (.inl (.inl (.inr l))))
  | underRight l => exact .inl (.inl (.inl (.inr l)))
  | lower l h k => exact .inl (.inl (.inr ⟨⟨l,h⟩,k⟩))
  | first h k => exact .inl (.inr ⟨⟨rfl,h⟩,k⟩)
  | second k => exact .inr ⟨⟨rfl,rfl⟩,k⟩

theorem check_iff (n : Nat) {x y : Tree} (lim : nodes x + nodes y ≤ n) :
    check n x y = true ↔ Below x y := by
  induction n generalizing x y with
  | zero => cases x <;> simp only [nodes] at lim <;> omega
  | succ n ih =>
    cases y with
    | stop => exact iff_of_false (by cases x <;> simp [check]) (fun h => by cases h)
    | join i a b =>
      cases x with
      | stop => exact iff_of_true rfl .stop
      | join j c d =>
        simp only [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
        rw [ih (x := join j c d) (y := a) (by simp only [nodes] at lim ⊢; omega),
            ih (x := join j c d) (y := b) (by simp only [nodes] at lim ⊢; omega),
            ih (x := c) (y := join i a b) (by simp only [nodes] at lim ⊢; omega),
            ih (x := d) (y := join i a b) (by simp only [nodes] at lim ⊢; omega),
            ih (x := c) (y := a) (by simp only [nodes] at lim ⊢; omega),
            ih (x := d) (y := b) (by simp only [nodes] at lim ⊢; omega)]
        exact clauses ..

def smaller (x y : Tree) := check (nodes x + nodes y) x y

theorem smaller_iff (x y : Tree) : smaller x y = true ↔ Below x y :=
  check_iff _ (Nat.le_refl _)

end FiniteCopy.CutOrder

#print axioms FiniteCopy.CutOrder.wf
#print axioms FiniteCopy.CutOrder.Below.composeBelow
#print axioms FiniteCopy.CutOrder.trichotomy
#print axioms FiniteCopy.CutOrder.smaller_iff
