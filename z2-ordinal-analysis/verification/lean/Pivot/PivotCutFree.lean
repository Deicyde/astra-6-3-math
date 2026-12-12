import PivotAtomRules

/-! The final normalizer takes a raw proof with its acceptance test.
Its result is data indexed by the original end sequent, with no cut
constructor, even on atoms. -/
namespace FiniteCopy
namespace Proof
open Branch

variable {R : Arithmetic} {k : ScopeLimit} {Γ : Sequent} {p : Proof}

def Finish (R : Arithmetic) (k : ScopeLimit) (p : Proof) :=
  p.check R = true → p.rows ≤ k.budget+2 → p.cutRank = 0 →
  p.atomicUse = true → p.within k → Solves R k (p.conclusion R)

def Finish.atEnd (a : Finish R k p) (q : p.check R = true ∧ p.conclusion R = Γ)
    (b : p.rows ≤ k.budget+2) (z : p.cutRank = 0) (m : p.atomicUse = true)
    (w : p.within k) : Solves R k Γ := by
  rw [←q.2]
  exact a q.1 b z m w

def finish (R : Arithmetic) (k : ScopeLimit) (p : Proof) : Finish R k p := by
  intro ok b z h c
  cases p with
  | ident Γ A =>
    rw [atomicUse,decide_eq_true_eq] at h
    exact .ident h
  | select Γ is p =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .select is ((finish R k p).atEnd ok b z h c)
  | cut Γ A p q =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [rows,Nat.max_le] at b
    simp only [cutRank,Nat.max_eq_zero_iff] at z
    rw [atomicUse,Bool.and_eq_true] at h
    exact .cut z.1 ((finish R k p).atEnd ok.1 b.2.1 z.2.1 h.1 c.1)
      ((finish R k q).atEnd ok.2 b.2.2 z.2.2 h.2 c.2)
  | negR Γ A B p =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [rows,Nat.max_le] at b
    exact .negR b.1 ((finish R k p).atEnd ok b.2 z h c)
  | negL Γ A B u p q =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [rows,Nat.max_le] at b
    rw [cutRank,Nat.max_eq_zero_iff] at z
    rw [atomicUse,Bool.and_eq_true] at h
    exact .negL b.1 u ((finish R k p).atEnd ok.1 b.2.1 z.1 h.1 c.1)
      ((finish R k q).atEnd ok.2 b.2.2 z.2 h.2 c.2)
  | comp Γ D p =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [rows,Nat.max_le] at b
    exact .comp (by omega) c.1 ((finish R k p).atEnd ok b.2 z h c.2)
  | ind Γ X t u v w =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [rows,Nat.max_le] at b
    simp only [cutRank,Nat.max_eq_zero_iff] at z
    simp only [atomicUse,Bool.and_eq_true] at h
    exact .ind X t ((finish R k u).atEnd ok.1.1 b.2.1 z.1 h.1.1 c.1)
      ((finish R k v).atEnd ok.1.2 b.2.2.1 z.2.1 h.1.2 c.2.1)
      ((finish R k w).atEnd ok.2 b.2.2.2 z.2.2 h.2 c.2.2)
  | refl _ x => exact .refl x
  | defn _ i args => exact .defn i args
  | zero _ x => exact .zero x
  | inj _ x y => exact .inj x y
  | subst Γ d A x y p =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [atomicUse,Bool.and_eq_true,decide_eq_true_eq] at h
    exact .subst d A h.1 x y ((finish R k p).atEnd ok b z h.2 c)
termination_by structural p

def cutFreeIn (ok : p.accepts R Γ = true) (l : p.demand ≤ k.budget)
    (b : ∀ a ∈ Γ, a.formula.rank+1 ≤ k.budget+2) (w : p.within k) : CutFree R k Γ :=
  let q := normalIn ok l b w
  (finish R k q.raw).atEnd ⟨q.ok,q.endAt⟩ q.cost q.atomic q.simple q.within Γ unity (Env.self R k Γ)

def cutFreeAt {k : Nat} (ok : p.accepts R Γ = true) (l : p.demand ≤ k)
    (b : ∀ a ∈ Γ, a.formula.rank+1 ≤ k+2) : CutFree R k Γ :=
  cutFreeIn (k := ScopeLimit.all k) ok l b (p.within_all k)

def endCost (Γ : Sequent) : Nat :=
  (Γ.map (fun a => a.formula.rank+1)).foldr max 0

theorem endCost_bound {a : Signed} (h : a ∈ Γ) : a.formula.rank+1 ≤ endCost Γ := by
  induction Γ with
  | nil => contradiction
  | cons b Γ ih =>
    change a.formula.rank+1 ≤ max (b.formula.rank+1) (endCost Γ)
    rcases List.mem_cons.mp h with rfl|m
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (ih m) (Nat.le_max_right _ _)

/-- The output budget is independent of every cut formula and
every equality transport in the input derivation. -/
def eliminate (ok : p.accepts R Γ = true) :
    CutFree R (ScopeLimit.all (max p.demand (endCost Γ - 2))) Γ :=
  cutFreeAt ok (Nat.le_max_left _ _) (fun _ m => by have := endCost_bound m; omega)

/-- Each comprehension in the analytic derivation is an instance
of a matrix in the particular input derivation. -/
def eliminateExact (ok : p.accepts R Γ = true) :
    CutFree R (p.origin (max p.demand (endCost Γ - 2))) Γ :=
  cutFreeIn ok (Nat.le_max_left _ _)
    (fun _ m => by have := endCost_bound m; simp only [origin]; omega) (p.within_origin _)

end Proof
end FiniteCopy

#print axioms FiniteCopy.Proof.eliminate

#print axioms FiniteCopy.Proof.eliminateExact
