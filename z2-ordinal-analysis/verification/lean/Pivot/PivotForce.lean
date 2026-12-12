import PivotLow

/-! Normalization by evaluation at finite sequent contexts. A realizer
is data, not an assumption about the consistency of a context. -/
namespace FiniteCopy
open Formula

def Force (R : Arithmetic) (k : ScopeLimit) (Γ : Sequent) : Source → Type
  | .eqn x y => Low R k (rhs (.eqn x y) :: Γ)
  | .mem x Y => Low R k (rhs (.mem x Y) :: Γ)
  | .neg A B => ∀ (Δ : Sequent) (s : Ren), Slice Γ Δ s → ∀ p : PairArg Unit,
      Force R k Δ (A.sub (Sub.put p s)) →
      Force R k Δ (B.sub (Sub.put p s)) → Low R k Δ
termination_by A => A.rank
decreasing_by all_goals rw [rank_sub,rank];omega

def Deny (R : Arithmetic) (k : ScopeLimit) (Γ : Sequent) (A : Source) :=
  ∀ (Δ : Sequent) (s : Ren), Slice Γ Δ s → Force R k Δ (A.sub s) → Low R k Δ

variable {R : Arithmetic} {k : ScopeLimit} {Γ Δ Θ : Sequent} {s t : Ren}
  {A B : Source} {x y : Term} {Y : SetExp Unit}

def Force.fromAtom (e : A.rank = 0) (p : Low R k (rhs A::Γ)) : Force R k Γ A := by
  cases A with
  | mem | eqn => rw [Force];exact p
  | neg => rw [rank] at e;contradiction

def Force.atom (v : Force R k Γ A) (e : A.rank = 0) : Low R k (rhs A::Γ) := by
  cases A with
  | mem | eqn => rw [Force] at v;exact v
  | neg => rw [rank] at e;contradiction

def Force.make (v : ∀ (Δ : Sequent) (s : Ren), Slice Γ Δ s → ∀ p : PairArg Unit,
    Force R k Δ (A.sub (Sub.put p s)) → Force R k Δ (B.sub (Sub.put p s)) → Low R k Δ) :
    Force R k Γ (A.neg B) := by rw [Force]; exact v

def Force.use (v : Force R k Γ (A.neg B)) (m : Slice Γ Δ s) (p : PairArg Unit) :
    Force R k Δ (A.sub (Sub.put p s)) → Force R k Δ (B.sub (Sub.put p s)) → Low R k Δ := by
  rw [Force] at v
  exact v _ _ m p

theorem Sub.lift_put (s t : Ren) (p : PairArg Unit) :
    s.lift.comp (Sub.put p t) = Sub.put p (s.comp t) := by
  apply Sub.ext
  · intro; rfl
  · rintro (_|i)
    · rfl
    exact Term.bump_put t p (s.num i)
  rintro (_|i)
  · rfl
  exact SetExp.bump_put t p (s.set i)

theorem Formula.pass (A : Source) (s t : Ren) (p : PairArg Unit) :
    (A.sub s.lift).sub (Sub.put p t) = A.sub (Sub.put p (s.comp t)) := by
  rw [sub_sub,Sub.lift_put]

def Force.move (v : Force R k Γ A) (m : Slice Γ Δ s) : Force R k Δ (A.sub s) := by
  cases A with
  | mem | eqn =>
    exact Force.fromAtom rfl ((v.atom rfl).move (m.entry _))
  | neg A B =>
    rw [Formula.sub]
    apply Force.make
    intro Θ t n p a b
    rw [Formula.pass] at a b
    exact v.use (m.trans n) p a b

def Deny.move (d : Deny R k Γ A) (m : Slice Γ Δ s) : Deny R k Δ (A.sub s) := by
  intro Θ t l v
  rw [sub_sub] at v
  exact d _ _ (m.trans l) v

def Force.absurd (v : Force R k Γ A) (d : Deny R k Γ A) : Low R k Γ :=
  d Γ unity (Slice.refl _) (by rw [Formula.unity];exact v)

def Force.add (v : Force R k Γ A) (a : Signed) : Force R k (a::Γ) A := by
  have w := v.move ((Slice.refl Γ).add a)
  rw [Formula.unity] at w
  exact w

def Deny.add (v : Deny R k Γ A) (a : Signed) : Deny R k (a::Γ) A := by
  have w := v.move ((Slice.refl Γ).add a)
  rw [Formula.unity] at w
  exact w

def Deny.atom (e : A.rank = 0) (u : rhs A ∈ Γ) : Deny R k Γ A := by
  intro Δ s w a
  exact (a.atom (by rwa [rank_sub])).contract (w _ u)

def Again (R : Arithmetic) (k : ScopeLimit) (Γ : Sequent) (A : Source) :=
  ∀ (Δ : Sequent) (s : Ren), Slice Γ Δ s → Deny R k Δ (A.sub s) → Low R k Δ

def Again.atomic (v : Again R k Γ A) (e : A.rank = 0) : Force R k Γ A :=
  Force.fromAtom e (v _ _ ((Slice.refl Γ).add (rhs A)) (by
    rw [Formula.unity]
    exact Deny.atom e List.mem_cons_self))

def Again.stable (v : Again R k Γ A) : Force R k Γ A := by
  cases A with
  | eqn | mem => exact v.atomic rfl
  | neg A B =>
    apply Force.make
    intro Δ s m p a b
    apply v Δ s m
    intro Θ t w q
    rw [Formula.sub,Formula.sub] at q
    apply q.use (Slice.refl Θ) (p.sub t)
    · rw [Formula.pass,Formula.pass,Sub.identity_right]
      have z := a.move w
      rw [Formula.twin] at z
      exact z
    rw [Formula.pass,Formula.pass,Sub.identity_right]
    have z := b.move w
    rw [Formula.twin] at z
    exact z

end FiniteCopy
