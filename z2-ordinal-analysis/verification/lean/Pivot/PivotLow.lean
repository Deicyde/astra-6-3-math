import PivotTiny

/-! Closure rules for bounded, atomic-cut proofs stable under substitution. -/
namespace FiniteCopy
open Formula Comprehension

variable {R : Arithmetic} {k : ScopeLimit} {Γ Δ : Sequent} {s : Ren}
  {A B D : Source} {x y t : Term} {X : SetExp Unit} {d : Side} {u : PairArg Unit}

def Tiny.negR (b : (A.neg B).rank+1 ≤ k.budget+2) (p : Tiny R k (SQ.body Γ A B)) :
    Tiny R k (rhs (A.neg B) :: Γ) :=
  ⟨.negR Γ A B p.raw,by simp [Proof.check,p.ok,p.endAt],rfl,
    Nat.max_le.mpr ⟨b,p.cost⟩,p.atomic,p.simple,p.within⟩

def Tiny.negL (b : (A.neg B).rank+1 ≤ k.budget+2) (u : PairArg Unit)
    (p : Tiny R k (rhs (A.inst u)::Γ)) (q : Tiny R k (rhs (B.inst u)::Γ)) :
    Tiny R k (lhs (A.neg B) :: Γ) :=
  ⟨.negL Γ A B u p.raw q.raw,by simp [Proof.check,p.ok,p.endAt,q.ok,q.endAt],rfl,
    Nat.max_le.mpr ⟨b,Nat.max_le.mpr ⟨p.cost,q.cost⟩⟩,by simp [Proof.cutRank,p.atomic,q.atomic],
    by simp [Proof.atomicUse,p.simple,q.simple],⟨p.within,q.within⟩⟩

def Tiny.comp (b : D.rank+1 ≤ k.budget) (m : k.allows D) (p : Tiny R k (SQ.comp Γ D)) : Tiny R k Γ :=
  ⟨.comp Γ D p.raw,by simp [Proof.check,p.ok,p.endAt],rfl,
    Nat.max_le.mpr ⟨Nat.add_le_add_right b 2,p.cost⟩,p.atomic,p.simple,⟨m,p.within⟩⟩

def Tiny.ind (p : Tiny R k (SQ.base Γ X)) (q : Tiny R k (SQ.step Γ X))
    (r : Tiny R k (SQ.goal Γ X t)) : Tiny R k Γ :=
  ⟨.ind Γ X t p.raw q.raw r.raw,by simp [Proof.check,p.ok,p.endAt,q.ok,q.endAt,r.ok,r.endAt],rfl,
    Nat.max_le.mpr ⟨Nat.le_add_left _ _,Nat.max_le.mpr ⟨p.cost,Nat.max_le.mpr ⟨q.cost,r.cost⟩⟩⟩,
    by simp [Proof.cutRank,p.atomic,q.atomic,r.atomic],
    by simp [Proof.atomicUse,p.simple,q.simple,r.simple],⟨p.within,q.within,r.within⟩⟩

def Tiny.subst (x : Term) (h : A.rank = 0) (p : Tiny R k (SQ.replace Γ d A y)) :
    Tiny R k (lhs (.eqn x y) :: SQ.replace Γ d A x) :=
  ⟨.subst Γ d A x y p.raw,by simp [Proof.check,p.ok,p.endAt],rfl,p.cost,p.atomic,
    by simp [Proof.atomicUse,h,p.simple],p.within⟩

def Low.negR (b : (A.neg B).rank+1 ≤ k.budget+2) (p : Low R k (SQ.body Γ A B)) :
    Low R k (rhs (A.neg B) :: Γ) := by
  intro s
  refine Tiny.negR (A := A.sub s.lift) (B := B.sub s.lift) (Γ := Γ.act s) ?_ ?_
  · rw [←Formula.sub,rank_sub]; exact b
  have a := p s.lift
  simp only [SQ.body,Sequent.act_cons,Signed.act_lhs,Sequent.lift_act] at a
  exact a

def Low.negL (b : (A.neg B).rank+1 ≤ k.budget+2) (u : PairArg Unit)
    (p : Low R k (rhs (A.inst u) :: Γ)) (q : Low R k (rhs (B.inst u) :: Γ)) :
    Low R k (lhs (A.neg B) :: Γ) := by
  intro s
  refine Tiny.negL (A := A.sub s.lift) (B := B.sub s.lift) (Γ := Γ.act s) ?_ (u.sub s) ?_ ?_
  · rw [←Formula.sub,rank_sub]; exact b
  · rw [←inst_sub]; exact p s
  rw [←inst_sub]; exact q s

def Low.comp (b : D.rank+1 ≤ k.budget) (m : k.allows D) (p : Low R k (SQ.comp Γ D)) : Low R k Γ := by
  intro s
  have a := p s.lift
  simp only [SQ.comp,Sequent.act_cons,Signed.act_lhs,Sequent.lift_act,forward_sub,backward_sub] at a
  exact Tiny.comp (D := D.sub s.lift) (by rw [rank_sub];exact b) (k.closed m s) a

def Low.ind (p : Low R k (SQ.base Γ X)) (q : Low R k (SQ.step Γ X))
    (r : Low R k (SQ.goal Γ X t)) : Low R k Γ := by
  intro s
  have a := q s.lift
  simp only [SQ.step,Sequent.act_cons,Signed.act_lhs,Signed.act_rhs,Sequent.lift_act,
    Formula.sub,SetExp.bump_lift] at a
  exact Tiny.ind (X := X.sub s) (t := t.sub s.num) (p s) a (r s)

theorem SQ.replace_act (s : Ren) (Γ : Sequent) (d : Side) (A : Source) (x : Term) :
    (SQ.replace Γ d A x).act s =
      SQ.replace (Γ.act s) d (A.sub s.lift) (x.sub s.num) := by
  simp only [SQ.replace,Sequent.act_cons,Signed.act,inst_sub,PairArg.num_sub]

def Low.subst (x : Term) (h : A.rank = 0) (p : Low R k (SQ.replace Γ d A y)) :
    Low R k (lhs (.eqn x y) :: SQ.replace Γ d A x) := by
  intro s
  have q := p s
  rw [SQ.replace_act] at q
  rw [Sequent.act_cons,SQ.replace_act]
  exact Tiny.subst (x.sub s.num) (by rwa [rank_sub]) q

def Low.refl (x : Term) : Low R k (rhs (.eqn x x) :: Γ) :=
  fun s => ⟨.refl (Γ.act s) (x.sub s.num),rfl,rfl,Nat.zero_le _,rfl,rfl,trivial⟩

theorem SQ.equation_act (s : Ren) (R : Arithmetic) (i : Nat) (args : List Term) :
    (SQ.equation R i args).sub s = SQ.equation R i (args.map (Term.sub s.num)) := by
  rw [SQ.equation,SQ.equation,R.instance_sub];rfl

def Low.defn (i : Nat) (args : List Term) : Low R k (rhs (SQ.equation R i args) :: Γ) := by
  intro s
  rw [Sequent.act_cons,Signed.act_rhs,SQ.equation_act]
  exact ⟨.defn (Γ.act s) i (args.map (Term.sub s.num)),rfl,rfl,Nat.zero_le _,rfl,rfl,trivial⟩

def Low.zero (x : Term) : Low R k (lhs (.eqn x.succ (.lit 0)) :: Γ) :=
  fun s => ⟨.zero (Γ.act s) (x.sub s.num),rfl,rfl,Nat.zero_le _,rfl,rfl,trivial⟩

def Low.inj (x y : Term) : Low R k (lhs (.eqn x.succ y.succ) :: rhs (.eqn x y) :: Γ) :=
  fun s => ⟨.inj (Γ.act s) (x.sub s.num) (y.sub s.num),rfl,rfl,Nat.zero_le _,rfl,rfl,trivial⟩

end FiniteCopy
