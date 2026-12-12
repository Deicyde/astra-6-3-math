import PivotForce

/-! Reflection of small signed occurrences into realizers. Negative
formulas use one row above their own rank, without a cut on the formula. -/
namespace FiniteCopy
open Formula

structure Reflects (R : Arithmetic) (k : ScopeLimit) (A : Source) where
  left : ∀ {Γ : Sequent}, lhs A ∈ Γ → Force R k Γ A
  right : ∀ {Γ : Sequent}, rhs A ∈ Γ → Deny R k Γ A

variable {R : Arithmetic} {k : ScopeLimit} {Γ Δ : Sequent} {s : Ren} {A B : Source}

def Reflects.atomic (e : A.rank = 0) : Reflects R k A :=
  ⟨fun h => Force.fromAtom e (Low.id e h),fun h => Deny.atom e h⟩

def Force.quote (v : Force R k Γ A) (a : Reflects R k A) : Low R k (rhs A :: Γ) :=
  (v.add _).absurd (a.right List.mem_cons_self)

def Reflects.negative (b : (A.neg B).rank+1 ≤ k.budget+2)
    (a : ∀ s : Ren, Reflects R k (A.sub s)) (c : ∀ s : Ren, Reflects R k (B.sub s)) :
    Reflects R k (A.neg B) where
  left := by
    intro Γ l
    apply Force.make
    intro Δ s w p x y
    apply Low.contract (a := lhs ((A.neg B).sub s)) _ (w _ l)
    refine Low.negL (A := A.sub s.lift) (B := B.sub s.lift) ?_ p ?_ ?_
    · rw [←Formula.sub,rank_sub];exact b
    · rw [under_inst];exact x.quote (a _)
    rw [under_inst];exact y.quote (c _)
  right := by
    intro Γ r Δ s w v
    apply Low.contract (a := rhs ((A.neg B).sub s)) _ (w _ r)
    refine Low.negR (A := A.sub s.lift) (B := B.sub s.lift) ?_ ?_
    · rw [←Formula.sub,rank_sub];exact b
    rw [Formula.sub] at v
    have e := ((Slice.under Δ).add (lhs (B.sub s.lift))).add (lhs (A.sub s.lift))
    apply v.use e fresh
    · rw [Sub.eta,Formula.unity]
      exact (a _).left List.mem_cons_self
    rw [Sub.eta,Formula.unity]
    exact (c _).left (List.mem_cons_of_mem _ List.mem_cons_self)

def reflectAt (R : Arithmetic) (k : ScopeLimit) (A : Source) :
    ∀ s : Ren, A.rank+1 ≤ k.budget+2 → Reflects R k (A.sub s) := by
  cases A with
  | eqn | mem => exact fun _ _ => Reflects.atomic rfl
  | neg A B =>
    intro s b
    rw [Formula.sub]
    apply Reflects.negative (by rw [←Formula.sub,rank_sub];exact b)
    · intro t
      rw [sub_sub]
      exact reflectAt R k A _ (by rw [rank] at b;omega)
    intro t
    rw [sub_sub]
    exact reflectAt R k B _ (by rw [rank] at b;omega)
termination_by structural A

def reflectSmall (R : Arithmetic) (k : ScopeLimit) (A : Source) (b : A.rank+1 ≤ k.budget+2) :
    Reflects R k A := by
  have a := reflectAt R k A unity b
  rw [Formula.unity] at a
  exact a

end FiniteCopy
