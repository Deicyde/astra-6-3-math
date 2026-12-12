import PivotJump

/-! Primitive recursion with a single oracle. A context consists of a
type of inputs and a family of numerical projections. Primitive recursion
adds the index and previous value to those parameters. The syntax has
the usual substitution property, proved below. -/
namespace FiniteCopy

abbrev Inputs (X : Type) := (X → Nat) → Prop

def more {X : Type} (V : Inputs X) : Inputs (X × Nat × Nat) :=
  fun a => a = (fun z => z.2.1) ∨ a = (fun z => z.2.2) ∨
    ∃ v, V v ∧ a = (fun z => v z.1)

def foldNum {X : Type} (a : X → Nat) (b : X × Nat × Nat → Nat) (z : X) : Nat → Nat
  | 0 => a z
  | i+1 => b (z,i,foldNum a b z i)

/-- Primitive recursive expressions relative to f. -/
inductive Built (f : Nat → Nat) : {X : Type} → Inputs X → (X → Nat) → Prop where
  | var {X : Type} {V : Inputs X} {a} : V a → Built f V a
  | zero {X : Type} {V : Inputs X} : Built f V (fun _ => 0)
  | succ {X : Type} {V : Inputs X} {a} : Built f V a → Built f V (fun z => a z + 1)
  | ask {X : Type} {V : Inputs X} {a} : Built f V a → Built f V (fun z => f (a z))
  | loop {X : Type} {V : Inputs X} {a b n} :
      Built f V a → Built f (more V) b → Built f V n →
      Built f V (fun z => foldNum a b z (n z))

def original : Inputs Nat := fun v => v = id

def PR (f g : Nat → Nat) := Built f original g

variable {X Y : Type} {V : Inputs X} {W : Inputs Y}
  {f g u : Nat → Nat} {a b n : X → Nat}

theorem Built.congr (h : Built f V a) (e : ∀ z, a z = b z) : Built f V b :=
  (funext e : a = b) ▸ h

theorem Built.const (m : Nat) : Built f V (fun _ => m) := by
  induction m with
  | zero => exact .zero
  | succ m ih => exact .succ ih

theorem Built.index : Built f (more V) (fun z => z.2.1) := .var (.inl rfl)
theorem Built.prev : Built f (more V) (fun z => z.2.2) := .var (.inr (.inl rfl))

def widen (s : Y → X) (z : Y × Nat × Nat) := (s z.1,z.2)

theorem foldNum_sub (a : X → Nat) (b : X × Nat × Nat → Nat) (s : Y → X) (z : Y) (i : Nat) :
    foldNum (fun y => a (s y)) (fun y => b (widen s y)) z i = foldNum a b (s z) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [foldNum,ih,foldNum];rfl

theorem Built.rename (h : Built f V a) (s : Y → X) (p : ∀ v, V v → W (fun z => v (s z))) :
    Built f W (fun z => a (s z)) := by
  induction h generalizing Y with
  | var h => exact .var (p _ h)
  | zero => exact .zero
  | succ _ ih => exact .succ (ih s p)
  | ask _ ih => exact .ask (ih s p)
  | @loop _ U _ _ _ _ _ _ ia ib ic =>
    have lifts : ∀ v, more U v → more W (fun z => v (widen s z)) := by
      intro v q
      rcases q with rfl|rfl|⟨v,r,rfl⟩
      · exact .inl rfl
      · exact .inr (.inl rfl)
      exact .inr (.inr ⟨_,p _ r,rfl⟩)
    exact (Built.loop (ia s p) (ib (widen s) lifts) (ic s p)).congr (fun z => foldNum_sub ..)

theorem Built.up (h : Built f V a) : Built f (more V) (fun z => a z.1) :=
  h.rename Prod.fst (fun v p => .inr (.inr ⟨v,p,rfl⟩))

theorem Built.subst (h : Built f V a) (s : Y → X)
    (p : ∀ v, V v → Built f W (fun z => v (s z))) :
    Built f W (fun z => a (s z)) := by
  induction h generalizing Y with
  | var h => exact p _ h
  | zero => exact .zero
  | succ _ ih => exact .succ (ih s p)
  | ask _ ih => exact .ask (ih s p)
  | @loop _ U _ _ _ _ _ _ ia ib ic =>
    have lifts : ∀ v, more U v → Built f (more W) (fun z => v (widen s z)) := by
      intro v q
      rcases q with rfl|rfl|⟨v,r,rfl⟩
      · exact .index
      · exact .prev
      exact (p _ r).up
    exact (Built.loop (ia s p) (ib (widen s) lifts) (ic s p)).congr (fun z => foldNum_sub ..)

theorem PR.apply (p : PR f g) (h : Built f V a) : Built f V (fun z => g (a z)) :=
  Built.subst p a (by rintro v (e : v = id);rw [e];exact h)

theorem Built.transfer (h : Built f V a) (pr : PR g f) : Built g V a := by
  induction h with
  | var h => exact .var h
  | zero => exact .zero
  | succ _ ih => exact .succ ih
  | ask _ ih => exact pr.apply ih
  | loop _ _ _ ia ib ic => exact .loop ia ib ic

theorem PR.trans (p : PR f g) (q : PR g u) : PR f u := Built.transfer q p

theorem PR.refl (f : Nat → Nat) : PR f f := Built.ask (Built.var (a := id) rfl)

theorem PR.input (f : Nat → Nat) : PR f id := .var rfl

theorem PR.comp (p : PR f g) (q : PR f u) : PR f (fun n => g (u n)) := p.apply q

end FiniteCopy
