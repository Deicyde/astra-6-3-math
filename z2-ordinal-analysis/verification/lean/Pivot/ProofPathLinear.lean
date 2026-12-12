import ProofPathOrder

/-! Strict linearity and a finite comparison test for the proof path order. -/
namespace FiniteCopy.CutOrder
open Tree
variable {i j : Nat} {a b c d x y z : Tree}

namespace Below

theorem bounded (n : Nat) : ∀ {x y z : Tree}, Below x y → Below y z →
    nodes x + nodes y + nodes z ≤ n → Below x z := by
  induction n with
  | zero =>
    intro x y z _ _ lim
    cases x <;> simp only [nodes] at lim <;> omega
  | succ n ih =>
    intro x y z p q lim
    cases q with
    | left => exact .underLeft p
    | right => exact .underRight p
    | underLeft l => exact .underLeft (ih p l (by simp only [nodes] at lim ⊢;omega))
    | underRight l => exact .underRight (ih p l (by simp only [nodes] at lim ⊢;omega))
    | stop => cases p
    | lower l l₁ l₂ =>
      have v := Below.lower l l₁ l₂
      cases p with
      | stop => exact .stop
      | left => exact l₁
      | right => exact l₂
      | underLeft h => exact ih h l₁ (by simp only [nodes] at lim ⊢;omega)
      | underRight h => exact ih h l₂ (by simp only [nodes] at lim ⊢;omega)
      | lower e a b => exact .lower (Nat.lt_trans e l) (ih a v (by simp only [nodes] at lim ⊢;omega)) (ih b v (by simp only [nodes] at lim ⊢;omega))
      | first e b => exact .lower l (ih e l₁ (by simp only [nodes] at lim ⊢;omega)) (ih b v (by simp only [nodes] at lim ⊢;omega))
      | second e => exact .lower l l₁ (ih e l₂ (by simp only [nodes] at lim ⊢;omega))
    | first l r =>
      have v := Below.first l r
      cases p with
      | stop => exact .stop
      | left => exact .underLeft l
      | right => exact r
      | underLeft h => exact .underLeft (ih h l (by simp only [nodes] at lim ⊢;omega))
      | underRight h => exact ih h r (by simp only [nodes] at lim ⊢;omega)
      | lower e a b => exact .lower e (ih a v (by simp only [nodes] at lim ⊢;omega)) (ih b v (by simp only [nodes] at lim ⊢;omega))
      | first e b => exact .first (ih e l (by simp only [nodes] at lim ⊢;omega)) (ih b v (by simp only [nodes] at lim ⊢;omega))
      | second e => exact .first l (ih e r (by simp only [nodes] at lim ⊢;omega))
    | @second i a b d r =>
      have v := Below.second (i:=i) (a:=a) r
      cases p with
      | stop => exact .stop
      | left => exact .left
      | right => exact .underRight r
      | underLeft h => exact .underLeft h
      | underRight h => exact .underRight (ih h r (by simp only [nodes] at lim ⊢;omega))
      | lower e a b => exact .lower e (ih a v (by simp only [nodes] at lim ⊢;omega)) (ih b v (by simp only [nodes] at lim ⊢;omega))
      | first e b => exact .first e (ih b v (by simp only [nodes] at lim ⊢;omega))
      | second e => exact .second (ih e r (by simp only [nodes] at lim ⊢;omega))

theorem composeBelow (p : Below x y) (q : Below y z) : Below x z :=
  bounded _ p q (Nat.le_refl _)

end Below

theorem Below.asymm (p : Below x y) (q : Below y x) : False :=
  Below.irrefl x (p.composeBelow q)

theorem trichotomy (x y : Tree) : Below x y ∨ x = y ∨ Below y x := by
  match x,y with
  | stop, stop => exact .inr (.inl rfl)
  | stop, join .. => exact .inl .stop
  | join .., stop => exact .inr (.inr .stop)
  | join i a b, join j c d =>
    rcases trichotomy a (join j c d) with ax|eq|xa
    · rcases trichotomy b (join j c d) with bx|eq|xb
      · rcases trichotomy c (join i a b) with cy|eq|yc
        · rcases trichotomy d (join i a b) with dy|eq|yd
          · rcases Nat.lt_trichotomy i j with ij|rfl|ji
            · exact .inl (.lower ij ax bx)
            · rcases trichotomy a c with ac|rfl|ca
              · exact .inl (.first ac bx)
              · rcases trichotomy b d with bd|rfl|db
                · exact .inl (.second bd)
                · exact .inr (.inl rfl)
                exact .inr (.inr (.second db))
              exact .inr (.inr (.first ca dy))
            exact .inr (.inr (.lower ji cy dy))
          · exact .inl (eq ▸ (Below.right (i:=j) (a:=c) (b:=d)))
          exact .inl (.underRight yd)
        · exact .inl (eq ▸ (Below.left (i:=j) (a:=c) (b:=d)))
        exact .inl (.underLeft yc)
      · exact .inr (.inr (eq ▸ (Below.right (i:=i) (a:=a) (b:=b))))
      exact .inr (.inr (.underRight xb))
    · exact .inr (.inr (eq ▸ (Below.left (i:=i) (a:=a) (b:=b))))
    exact .inr (.inr (.underLeft xa))
termination_by nodes x + nodes y
decreasing_by all_goals simp only [nodes] <;> omega

end FiniteCopy.CutOrder
