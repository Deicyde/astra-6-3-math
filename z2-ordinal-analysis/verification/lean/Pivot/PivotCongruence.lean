import PivotReflect

/-! Equality transport at unbounded formula rank, reconstructed using
atomic cuts. Passing through a binder first raises the supplied pair. -/
namespace FiniteCopy
open Formula

variable {R : Arithmetic} {k : ScopeLimit} {Γ Δ : Sequent} {s : Ren}
  {A B : Source} {x y : Term}

def Low.keep (p : Low R k (lhs A::Γ)) (a : Signed) : Low R k (lhs A::a::Γ) :=
  p.weaken (by
    intro b m
    simp only [List.mem_cons] at m ⊢
    exact m.imp_right (.inr ·))

def Low.skip (p : Low R k (rhs A::Γ)) (a : Signed) : Low R k (rhs A::a::Γ) :=
  p.weaken (by
    intro b m
    simp only [List.mem_cons] at m ⊢
    exact m.imp_right (.inr ·))

theorem Term.bump_at (t : Term) (p : PairArg Unit) :
    t.bump.sub (Sub.single p).num = t := by
  rw [Sub.single,Term.bump_put]
  exact Term.sub_id _

theorem PairArg.raise_at (p q : PairArg Unit) : (p.sub raiseOne).sub (Sub.single q) = p := by
  cases p with
  | mk a b =>
    change PairArg.mk (a.bump.sub (Sub.single q).num) (b.bump.sub (Sub.single q)) = _
    rw [Term.bump_at,Sub.single,SetExp.bump_put]
    cases b <;> rfl

def Low.symmetric (p : Low R k (rhs (.eqn x y)::Γ)) : Low R k (rhs (.eqn y x)::Γ) := by
  let A := (eqn y.bump (.var 0) : Source)
  have e (t : Term) : SQ.replace Γ .right A t = rhs (.eqn y t) :: Γ := by
    change rhs (.eqn (y.bump.sub (Sub.single (.numberOnly t)).num) t) :: Γ = _
    rw [Term.bump_at]
  have q : Low R k (SQ.replace Γ .right A y) := by rw [e];exact .refl _
  have r := q.subst x rfl
  rw [e] at r
  exact (p.skip _).eqCut r

def Low.transport (p : Low R k (rhs (.eqn x y)::Γ)) (A : Source) (h : A.rank = 0)
    (q : Low R k (rhs (A.inst (.numberOnly x))::Γ)) :
    Low R k (rhs (A.inst (.numberOnly y))::Γ) :=
  (p.symmetric.skip _).eqCut (Low.subst (d := .right) (A := A) (y := x) y h q)

theorem Formula.exchange (A : Source) (s : Ren) (x : Term) (p : PairArg Unit) :
    (A.sub (Sub.single (.numberOnly x)).lift).sub (Sub.put p s) =
    ((A.sub s.lift.lift).inst (p.sub raiseOne)).inst (.numberOnly (x.sub s.num)) := by
  rw [←under_inst,sub_sub,Sub.lift_comp,Sub.single_comp,PairArg.num_sub,←Sub.lift_single,
    ←Sub.lift_comp,←sub_sub,under_inst]
  rw [inst,inst,sub_sub (Sub.single (p.sub raiseOne)),Sub.single_comp,PairArg.raise_at]

def Force.rewrite {Γ : Sequent} {x y : Term} (A : Source) (p : Force R k Γ (.eqn x y))
    (q : Force R k Γ (A.inst (.numberOnly x))) :
    Force R k Γ (A.inst (.numberOnly y)) := by
  cases A with
  | mem | eqn => exact Force.fromAtom rfl ((p.atom rfl).transport _ rfl (q.atom rfl))
  | neg A B =>
    rw [inst,Formula.sub] at q ⊢
    apply Force.make
    intro Δ s w z a b
    have e := ((p.move w).atom rfl).symmetric
    have v := Force.fromAtom (A := eqn (y.sub s.num) (x.sub s.num)) rfl e
    apply q.use w z
    · rw [Formula.exchange] at a ⊢
      exact Force.rewrite _ v a
    rw [Formula.exchange] at b ⊢
    exact Force.rewrite _ v b
termination_by A.rank
decreasing_by all_goals subst_vars; simp only [inst,rank_sub,rank];omega

def Deny.rewrite (A : Source) (p : Force R k Γ (.eqn x y))
    (q : Deny R k Γ (A.inst (.numberOnly x))) :
    Deny R k Γ (A.inst (.numberOnly y)) := by
  intro Δ s w a
  apply q _ _ w
  rw [inst_sub,PairArg.num_sub] at a ⊢
  have e := ((p.move w).atom rfl).symmetric
  exact Force.rewrite _ (Force.fromAtom (A := eqn (y.sub s.num) (x.sub s.num)) rfl e) a

end FiniteCopy
