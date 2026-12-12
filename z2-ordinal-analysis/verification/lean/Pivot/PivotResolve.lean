import PivotFeed

/-! Normalizing every source rule at any world and any substitution.
The input cut formula has no rank restriction. -/
namespace FiniteCopy
open Formula Comprehension

namespace Resolves
variable {R : Arithmetic} {k : ScopeLimit} {Γ Δ Ξ : Sequent} {s t : Ren}
  {A B D : Source} {x y : Term} {X : SetExp Unit}

def pos (q : Resolves R k (rhs A::Ξ)) (v : Feed R k Γ Ξ s) : Force R k Γ (A.sub s) := by
  apply Again.stable
  intro Δ t w n
  rw [sub_sub] at n
  exact q _ _ ((v.move w).right n)

def ident (A : Source) : Resolves R k (lhs A :: rhs A :: Ξ) :=
  fun _ _ v => v.firstL.absurd v.tail.firstR

def cut (p : Resolves R k (rhs A::Ξ)) (q : Resolves R k (lhs A::Ξ)) : Resolves R k Ξ :=
  fun Γ s v => q Γ s (v.left (p.pos v))

def select (is : List Nat) (p : Resolves R k (Ξ.pick is)) : Resolves R k Ξ :=
  fun Γ s v => p Γ s (v.pick is)

def negR (p : Resolves R k (SQ.body Ξ A B)) : Resolves R k (rhs (A.neg B)::Ξ) := by
  intro Γ s v
  have q := v.firstR
  rw [Formula.sub] at q
  refine Force.absurd (Force.make ?_) q
  intro Δ t w u a b
  rw [Formula.pass] at a b
  exact p _ _ (((v.tail.bind w u).left b).left a)

def negL (u : PairArg Unit) (p : Resolves R k (rhs (A.inst u)::Ξ))
    (q : Resolves R k (rhs (B.inst u)::Ξ)) : Resolves R k (lhs (A.neg B)::Ξ) := by
  intro Γ s v
  have z := v.firstL
  rw [Formula.sub] at z
  have a := p.pos v.tail
  have b := q.pos v.tail
  rw [inst_sub,under_inst] at a b
  apply z.use (Slice.refl Γ) (u.sub s)
  · rw [Formula.pass,Sub.identity_right];exact a
  rw [Formula.pass,Sub.identity_right];exact b

def comp (h : D.rank+1 ≤ k.budget) (aD : k.allows D) (p : Resolves R k (SQ.comp Ξ D)) : Resolves R k Ξ := by
  intro Γ s v
  let E := D.sub s.lift
  let a := lhs (forward E)
  let b := lhs (backward E)
  have m : E.rank = D.rank := rank_sub _ _
  apply Low.comp (D := E) (by rwa [m]) (k.closed aD s)
  apply p _ s.lift
  refine (((v.lift.add b).add a).left ?_).left ?_
  · rw [backward_sub]
    exact (reflectSmall R k (backward E)
      (by rw [backward_rank,m];omega)).left (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [forward_sub]
  exact (reflectSmall R k (forward E) (by rw [forward_rank,m];omega)).left List.mem_cons_self

def ind (X : SetExp Unit) (t : Term)
    (p : Resolves R k (SQ.base Ξ X)) (q : Resolves R k (SQ.step Ξ X))
    (r : Resolves R k (SQ.goal Ξ X t)) : Resolves R k Ξ := by
  intro Γ s v
  let Y := X.sub s
  apply Low.ind (X := Y) (t := t.sub s.num)
  · let a := rhs (mem (.lit 0) Y)
    exact p _ s ((v.add a).right (Deny.atom rfl List.mem_cons_self))
  · let a := lhs (mem (.var 0) Y.bump)
    let b := rhs (mem (Term.var 0).succ Y.bump)
    apply q _ s.lift
    refine (((v.lift.add b).add a).right ?_).left ?_
    · rw [Formula.sub,SetExp.bump_lift]
      exact Deny.atom rfl (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [Formula.sub,SetExp.bump_lift]
    exact Force.fromAtom rfl (Low.id rfl List.mem_cons_self)
  let a := lhs (mem (t.sub s.num) Y)
  exact r _ s ((v.add a).left (Force.fromAtom rfl (Low.id rfl List.mem_cons_self)))

def refl (x : Term) : Resolves R k (rhs (eqn x x) :: Ξ) :=
  fun _ _ v => Force.absurd (Force.fromAtom rfl (.refl _)) v.firstR

def defn (i : Nat) (args : List Term) : Resolves R k (rhs (SQ.equation R i args)::Ξ) := by
  intro Γ s v
  have d := v.firstR
  rw [SQ.equation_act] at d
  exact Force.absurd (Force.fromAtom rfl (.defn _ _)) d

def zero (x : Term) : Resolves R k (lhs (eqn x.succ (.lit 0)) :: Ξ) :=
  fun _ _ v => (v.firstL.atom rfl).eqCut (.zero _)

def inj (x y : Term) : Resolves R k (lhs (eqn x.succ y.succ) :: rhs (eqn x y) :: Ξ) := by
  intro Γ s v
  have a := v.firstL.atom rfl
  have b := v.tail.firstR
  apply Force.absurd _ b
  exact Force.fromAtom rfl ((a.skip _).eqCut (Low.inj (x.sub s.num) (y.sub s.num)))

def subst (d : Side) (A : Source) (x y : Term) (p : Resolves R k (SQ.replace Ξ d A y)) :
    Resolves R k (lhs (.eqn x y) :: SQ.replace Ξ d A x) := by
  intro Γ s v
  have e : Force R k Γ (.eqn (x.sub s.num) (y.sub s.num)) := v.firstL
  apply p Γ s
  cases d with
  | left =>
    have a := Feed.firstL (A := A.inst (.numberOnly x)) v.tail
    refine v.tail.tail.left ?_
    rw [inst_sub,PairArg.num_sub] at a ⊢
    exact Force.rewrite _ e a
  | right =>
    have a := Feed.firstR (A := A.inst (.numberOnly x)) v.tail
    refine v.tail.tail.right ?_
    rw [inst_sub,PairArg.num_sub] at a ⊢
    exact Deny.rewrite _ e a

end Resolves
end FiniteCopy
