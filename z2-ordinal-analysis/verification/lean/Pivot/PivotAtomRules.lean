import PivotBranch

/-! Elimination of the residual atomic cuts, including through
eigenvariables, equality and both nonlogical rules. -/
namespace FiniteCopy.Branch.Solves
open Formula Comprehension

variable {R : Arithmetic} {k : ScopeLimit} {Γ Δ Θ Ξ : Sequent} {s t : Ren}
  {A B D : Source} {x y : Term}

def ident (z : A.rank = 0) : Solves R k (lhs A :: rhs A :: Ξ) :=
  fun _ _ w => (w.tail.no z).apply (w.yes z)

def cut (z : A.rank = 0) (p : Solves R k (rhs A :: Ξ)) (q : Solves R k (lhs A :: Ξ)) :
    Solves R k Ξ :=
  fun Γ s w => p Γ s (w.putR z fun Δ t m f =>
    q Δ (s.comp t) ((w.move m).putL z (by rw [sub_sub] at f; exact f)))

def select (is : List Nat) (p : Solves R k (Ξ.pick is)) : Solves R k Ξ :=
  fun _ _ w => p _ _ (w.pick is)

def negR (b : (A.neg B).rank+1 ≤ k.budget+2) (p : Solves R k (SQ.body Ξ A B)) :
    Solves R k (rhs (A.neg B)::Ξ) := by
  intro Γ s v
  refine CutFree.right (Γ := Γ) (A := A.sub s.lift) (B := B.sub s.lift)
    (v.head.present (by simp [Signed.act,rhs,rank_sub,rank])) ?_ ?_
  · rw [←Formula.sub,rank_sub]; exact b
  apply p _ s.lift
  exact (((v.tail.lift.add (lhs (B.sub s.lift))).add (lhs (A.sub s.lift))).slot
    (List.mem_cons_of_mem _ List.mem_cons_self)).slot List.mem_cons_self

def negL (b : (A.neg B).rank+1 ≤ k.budget+2) (u : PairArg Unit)
    (p : Solves R k (rhs (A.inst u)::Ξ)) (q : Solves R k (rhs (B.inst u)::Ξ)) :
    Solves R k (lhs (A.neg B)::Ξ) := by
  intro Γ s v
  refine CutFree.left (Γ := Γ) (A := A.sub s.lift) (B := B.sub s.lift)
    (v.head.present (by simp [Signed.act,lhs,rank_sub,rank])) ?_ (u.sub s) ?_ ?_
  · rw [←Formula.sub,rank_sub]; exact b
  · rw [←inst_sub]
    exact p _ s ((v.tail.add _).slot List.mem_cons_self)
  rw [←inst_sub]
  exact q _ s ((v.tail.add _).slot List.mem_cons_self)

def comp (b : D.rank+1 ≤ k.budget) (aD : k.allows D) (p : Solves R k (SQ.comp Ξ D)) : Solves R k Ξ := by
  intro Γ s v
  refine CutFree.comp (D.sub s.lift) (by rwa [rank_sub]) (k.closed aD s) ?_
  apply p _ s.lift
  let F := lhs (forward (D.sub s.lift))
  let G := lhs (backward (D.sub s.lift))
  refine ((v.lift.add G).add F).slot (u := lhs (backward D)) ?_ |>.slot ?_
  · rw [Signed.act_lhs, backward_sub]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  rw [Signed.act_lhs, forward_sub]
  exact List.mem_cons_self

def ind (X : SetExp Unit) (t : Term)
    (p : Solves R k (SQ.base Ξ X)) (q : Solves R k (SQ.step Ξ X))
    (r : Solves R k (SQ.goal Ξ X t)) : Solves R k Ξ := by
  intro Γ s v
  let Y := X.sub s
  apply CutFree.ind Y (t.sub s.num)
  · exact p _ s ((v.add _).slot List.mem_cons_self)
  · let a := lhs (mem (.var 0) Y.bump)
    let b := rhs (mem (Term.var 0).succ Y.bump)
    apply q _ s.lift
    refine (((v.lift.add b).add a).slot (u := rhs (mem (Term.var 0).succ X.bump)) ?_).slot ?_
    · rw [Signed.act_rhs,Formula.sub,SetExp.bump_lift]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    rw [Signed.act_lhs,Formula.sub,SetExp.bump_lift]
    exact List.mem_cons_self
  exact r _ s ((v.add _).slot List.mem_cons_self)

def refl (x : Term) : Solves R k (rhs (.eqn x x) :: Ξ) :=
  fun _ _ w => (w.no rfl).apply (.refl _)

def defn (i : Nat) (args : List Term) : Solves R k (rhs (SQ.equation R i args) :: Ξ) := by
  intro Γ s v
  have d := v.no rfl
  rw [SQ.equation_act] at d
  exact d.apply (.equation _ _)

def zero (x : Term) : Solves R k (lhs (eqn x.succ (.lit 0)) :: Ξ) :=
  fun _ _ w => .zero (w.yes rfl)

def inj (x y : Term) : Solves R k (lhs (eqn x.succ y.succ) :: rhs (eqn x y) :: Ξ) :=
  fun _ _ w => (w.tail.no rfl).apply (.cancel (w.yes rfl))

def subst (d : Side) (A : Source) (z : A.rank = 0) (x y : Term)
    (p : Solves R k (SQ.replace Ξ d A y)) :
    Solves R k (lhs (.eqn x y) :: SQ.replace Ξ d A x) := by
  intro Γ s v
  have e : Fact R Γ (.eqn (x.sub s.num) (y.sub s.num)) := v.yes rfl
  have h (t : Term) : (A.inst (.numberOnly t)).rank = 0 := by rwa [inst,rank_sub]
  apply p Γ s
  cases d with
  | left =>
    have f := Env.yes (A := A.inst (.numberOnly x)) v.tail (h x)
    refine v.tail.tail.putL (h y) ?_
    rw [inst_sub,PairArg.num_sub] at f ⊢
    exact .replace _ (by rwa [rank_sub]) e f
  | right =>
    have a := Env.no (A := A.inst (.numberOnly x)) v.tail (h x)
    refine v.tail.tail.putR (h y) ?_
    intro Δ t w f
    apply a Δ t w
    rw [sub_sub,inst_sub,PairArg.num_sub] at f ⊢
    have g : Fact R Δ (.eqn (y.sub (s.comp t).num) (x.sub (s.comp t).num)) :=
      Fact.symm ((v.move w).yes rfl)
    exact .replace (A.sub (s.comp t).lift) (by rwa [rank_sub]) g f

end FiniteCopy.Branch.Solves
