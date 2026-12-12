import PivotDominate

/-! Arithmetic, Boolean operations and tests in the primitive recursion
calculus. All closure lemmas are uniform in the input projections. -/
namespace FiniteCopy

variable {X : Type} {V : Inputs X} {f : Nat → Nat}
  {a b c : X → Nat} {P Q : X → Prop}

theorem Built.add (A : Built f V a) (B : Built f V b) :
    Built f V (fun z => a z + b z) := by
  apply (Built.loop A (.succ .prev) B).congr
  intro z
  induction b z with
  | zero => rfl
  | succ n ih => rw [foldNum];exact congrArg Nat.succ ih

theorem Built.mul (A : Built f V a) (B : Built f V b) :
    Built f V (fun z => a z * b z) := by
  apply (Built.loop .zero (Built.prev.add A.up) B).congr
  intro z
  induction b z with
  | zero => rfl
  | succ n ih => rw [foldNum,Nat.mul_succ];exact congrArg (· + a z) ih

theorem Built.pow (A : Built f V a) (B : Built f V b) :
    Built f V (fun z => a z ^ b z) := by
  apply (Built.loop (.const 1) (Built.prev.mul A.up) B).congr
  intro z
  induction b z with
  | zero => rfl
  | succ n ih => rw [foldNum,Nat.pow_succ];exact congrArg (· * a z) ih

theorem Built.pred (A : Built f V a) : Built f V (fun z => a z - 1) := by
  apply (Built.loop .zero .index A).congr
  intro z
  cases a z <;> rfl

theorem Built.sub (A : Built f V a) (B : Built f V b) :
    Built f V (fun z => a z - b z) := by
  apply (Built.loop A Built.prev.pred B).congr
  intro z
  induction b z with
  | zero => rfl
  | succ n ih =>
    rw [foldNum,←Nat.sub_sub]
    exact congrArg (· - 1) ih

theorem Built.choose0 (A : Built f V a) (B : Built f V b) (C : Built f V c) :
    Built f V (fun z => if a z = 0 then b z else c z) := by
  apply (Built.loop B C.up A).congr
  intro z
  cases a z <;> rfl

def Checks (f : Nat → Nat) (V : Inputs X) (P : X → Prop) :=
  ∃ a, Built f V a ∧ ∀ z, P z ↔ a z = 0

theorem Checks.branch [∀ z, Decidable (P z)] (p : Checks f V P)
    (B : Built f V b) (C : Built f V c) :
    Built f V (fun z => if P z then b z else c z) := by
  obtain ⟨a,A,e⟩ := p
  exact (A.choose0 B C).congr (fun z => by simp only [e])

theorem Checks.congr (p : Checks f V P) (e : ∀ z, P z ↔ Q z) : Checks f V Q :=
  (funext (fun z => propext (e z)) : P = Q) ▸ p

theorem Checks.up (p : Checks f V P) : Checks f (more V) (fun z => P z.1) := by
  obtain ⟨a,A,e⟩ := p
  exact ⟨_,A.up,fun _ => e _⟩

theorem Checks.indicator [∀ z, Decidable (P z)] (p : Checks f V P) :
    Built f V (fun z => if P z then 1 else 0) := p.branch (.const 1) .zero

theorem Checks.not (p : Checks f V P) : Checks f V (fun z => ¬ P z) := by
  obtain ⟨a,A,e⟩ := p
  refine ⟨_,A.choose0 (.const 1) .zero,?_⟩
  intro z
  simp only [e]
  split <;> omega

theorem Checks.and (p : Checks f V P) (q : Checks f V Q) :
    Checks f V (fun z => P z ∧ Q z) := by
  obtain ⟨a,A,e⟩ := p
  obtain ⟨b,B,d⟩ := q
  exact ⟨_,A.add B,fun z => by simp only [e,d];omega⟩

theorem Checks.or (p : Checks f V P) (q : Checks f V Q) :
    Checks f V (fun z => P z ∨ Q z) := by
  obtain ⟨a,A,e⟩ := p
  obtain ⟨b,B,d⟩ := q
  exact ⟨_,A.mul B,fun z => by simp only [e,d,Nat.mul_eq_zero]⟩

theorem Checks.ite [∀ z, Decidable (P z)] {S : X → Prop} (p : Checks f V P)
    (q : Checks f V Q) (r : Checks f V S) :
    Checks f V (fun z => if P z then Q z else S z) := by
  obtain ⟨a,A,e⟩ := q
  obtain ⟨b,B,d⟩ := r
  refine ⟨_,p.branch A B,?_⟩
  intro z
  dsimp only
  split
  · exact e _
  exact d _

theorem Built.le (A : Built f V a) (B : Built f V b) : Checks f V (fun z => a z ≤ b z) :=
  ⟨_,A.sub B,fun _ => by omega⟩

theorem Built.lt (A : Built f V a) (B : Built f V b) : Checks f V (fun z => a z < b z) :=
  A.succ.le B

theorem Built.eq (A : Built f V a) (B : Built f V b) : Checks f V (fun z => a z = b z) :=
  ((A.le B).and (B.le A)).congr (fun _ => by omega)

theorem Built.min (A : Built f V a) (B : Built f V b) :
    Built f V (fun z => min (a z) (b z)) := by
  apply ((A.le B).branch A B).congr
  intro z
  split <;> omega

theorem Built.max (A : Built f V a) (B : Built f V b) :
    Built f V (fun z => max (a z) (b z)) := by
  apply ((A.le B).branch B A).congr
  intro z
  split <;> omega

end FiniteCopy
