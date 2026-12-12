import PivotNormalize

/-! Cut-free sequents with finite arithmetic certificates at the leaves.
Only left atoms are assumed by a certificate. There is no inference
from a proof of a sequent with an additional formula to another proof
using that formula. -/
namespace FiniteCopy
open Formula

/-- Forward equations and transport of atomic facts under left assumptions. -/
inductive Fact (R : Arithmetic) (Γ : Sequent) : Source → Type where
  | use {A : Source} (atZero : A.rank = 0) (given : lhs A ∈ Γ) : Fact R Γ A
  | refl (x : Term) : Fact R Γ (.eqn x x)
  | equation (i : Nat) (args : List Term) : Fact R Γ (SQ.equation R i args)
  | cancel {x y : Term} (p : Fact R Γ (.eqn x.succ y.succ)) : Fact R Γ (.eqn x y)
  | replace {x y : Term} (A : Source) (atZero : A.rank = 0)
      (e : Fact R Γ (.eqn x y)) (p : Fact R Γ (A.inst (.numberOnly x))) :
      Fact R Γ (A.inst (.numberOnly y))

/-- Cumulative logical rules. In particular a left or right negative
formula has to occur in the conclusion. All derivations are finite. -/
inductive CutFree (R : Arithmetic) (k : ScopeLimit) : Sequent → Type where
  | done {Γ : Sequent} {A : Source} (h : rhs A ∈ Γ) (p : Fact R Γ A) : CutFree R k Γ
  | zero {Γ : Sequent} {x : Term} (p : Fact R Γ (.eqn x.succ (.lit 0))) : CutFree R k Γ
  | right {Γ : Sequent} {A B : Source} (h : rhs (A.neg B) ∈ Γ)
      (b : (A.neg B).rank+1 ≤ k.budget+2)
      (p : CutFree R k (SQ.body Γ A B)) : CutFree R k Γ
  | left {Γ : Sequent} {A B : Source} (h : lhs (A.neg B) ∈ Γ)
      (b : (A.neg B).rank+1 ≤ k.budget+2) (u : PairArg Unit)
      (p : CutFree R k (rhs (A.inst u) :: Γ))
      (q : CutFree R k (rhs (B.inst u) :: Γ)) : CutFree R k Γ
  | comp {Γ : Sequent} (D : Source) (b : D.rank+1 ≤ k.budget) (m : k.allows D)
      (p : CutFree R k (SQ.comp Γ D)) : CutFree R k Γ
  | ind {Γ : Sequent} (X : SetExp Unit) (t : Term)
      (p : CutFree R k (SQ.base Γ X)) (q : CutFree R k (SQ.step Γ X))
      (r : CutFree R k (SQ.goal Γ X t)) : CutFree R k Γ

variable {R : Arithmetic} {Γ Δ : Sequent} {s : Ren}
  {A : Source} {x y : Term}

theorem Fact.atomic (p : Fact R Γ A) : A.rank = 0 := by
  cases p with
  | use a => exact a
  | replace _ a _ _ => rwa [inst,rank_sub]
  | _ => rfl

def Fact.move {A : Source} (p : Fact R Γ A) (w : Slice Γ Δ s) : Fact R Δ (A.sub s) := by
  cases p with
  | use z h => exact .use (by rwa [rank_sub]) (w _ h)
  | refl t => exact .refl _
  | equation i args =>
    rw [SQ.equation_act]
    exact .equation _ _
  | cancel p => exact .cancel (Fact.move p w)
  | replace A z e p =>
    have q := Fact.move p w
    rw [inst_sub,PairArg.num_sub] at q ⊢
    exact .replace _ (by rwa [rank_sub]) (Fact.move e w) q
termination_by structural p

def Fact.symm (p : Fact R Γ (.eqn x y)) : Fact R Γ (.eqn y x) := by
  let A := (eqn (.var 0) x.bump : Source)
  have h (t : Term) : A.inst (.numberOnly t) = eqn t x := by
    change eqn t (x.bump.sub (Sub.single (.numberOnly t)).num) = _
    rw [Term.bump_at]
  rw [←h y]
  exact .replace A rfl p (by rw [h]; exact .refl _)

end FiniteCopy
