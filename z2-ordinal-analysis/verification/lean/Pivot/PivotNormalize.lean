import PivotResolve

/-! An executable structural recursion from the ordinary proof checker
to a second proof in the same calculus, using only atomic cuts. -/
namespace FiniteCopy

namespace Proof
variable {R : Arithmetic} {k : ScopeLimit} {Γ : Sequent} {p : Proof} {A : Source}

def point (a : p.check R = true → p.demand ≤ k.budget → p.within k → Resolves R k (p.conclusion R))
    (q : p.check R = true ∧ p.conclusion R = Γ) (l : p.demand ≤ k.budget)
    (w : p.within k) : Resolves R k Γ := by
  rw [←q.2]
  exact a q.1 l w

def reduce (R : Arithmetic) (k : ScopeLimit) (p : Proof) :
    p.check R = true → p.demand ≤ k.budget → p.within k → Resolves R k (p.conclusion R) := by
  intro ok b c
  cases p with
  | ident Γ A => exact .ident A
  | select Γ is p =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .select is (point (reduce R k p) ok b c)
  | cut Γ A p q =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [demand,Nat.max_le] at b
    exact .cut (point (reduce R k p) ok.1 b.1 c.1) (point (reduce R k q) ok.2 b.2 c.2)
  | negR Γ A B p =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .negR (point (reduce R k p) ok b c)
  | negL Γ A B u p q =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [demand,Nat.max_le] at b
    exact .negL u (point (reduce R k p) ok.1 b.1 c.1) (point (reduce R k q) ok.2 b.2 c.2)
  | comp Γ D p =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [demand,Nat.max_le] at b
    exact .comp b.1 c.1 (point (reduce R k p) ok b.2 c.2)
  | ind Γ X t u v w =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [demand,Nat.max_le] at b
    exact .ind X t (point (reduce R k u) ok.1.1 b.1 c.1)
      (point (reduce R k v) ok.1.2 b.2.1 c.2.1) (point (reduce R k w) ok.2 b.2.2 c.2.2)
  | refl _ x => exact .refl x
  | defn _ i args => exact .defn i args
  | zero _ x => exact .zero x
  | inj _ x y => exact .inj x y
  | subst Γ d A x y p =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .subst d A x y (point (reduce R k p) ok b c)
termination_by structural p

def normalIn (ok : p.accepts R Γ = true) (l : p.demand ≤ k.budget)
    (b : ∀ a ∈ Γ, a.formula.rank+1 ≤ k.budget+2) (w : p.within k) : Tiny R k Γ :=
  (point (reduce R k p) (parts ok) l w).close b

def normal {k : Nat} (ok : p.accepts R Γ = true) (l : p.demand ≤ k)
    (b : ∀ a ∈ Γ, a.formula.rank+1 ≤ k+2) : Tiny R k Γ :=
  normalIn (k := ScopeLimit.all k) ok l b (p.within_all k)

def rebuild (R : Arithmetic) (Γ : Sequent) (k : Nat) (p : Proof) : Proof :=
  if h : p.accepts R Γ = true ∧ p.demand ≤ k ∧ (∀ a ∈ Γ, a.formula.rank+1 ≤ k+2) then
    (normal h.1 h.2.1 h.2.2).raw
  else p

theorem rebuild_spec {k : Nat} (ok : p.accepts R Γ = true) (l : p.demand ≤ k)
    (b : ∀ a ∈ Γ, a.formula.rank+1 ≤ k+2) :
    let q := p.rebuild R Γ k
    q.accepts R Γ = true ∧ q.cutRank = 0 ∧ q.rows ≤ k+2 := by
  rw [rebuild,dif_pos ⟨ok,l,b⟩]
  exact ⟨(normal ok l b).accepted,(normal ok l b).atomic,(normal ok l b).cost⟩

/-- This height statistic ignores every logical cut and is independent
of the complexity of the induction derivations. -/
def compHeight (p : Proof) := max 3 p.demand + 4

def compress (R : Arithmetic) (Γ : Sequent) (p : Proof) :=
  p.rebuild R Γ (max 3 p.demand)

theorem compress_spec (ok : p.accepts R Γ = true)
    (b : ∀ a ∈ Γ, a.formula.rank ≤ 4) :
    let q := p.compress R Γ
    q.accepts R Γ = true ∧ q.cutRank = 0 ∧ q.seedHeight ≤ p.compHeight := by
  have l : ∀ a ∈ Γ, a.formula.rank+1 ≤ max 3 p.demand + 2 :=
    fun a m => by have := b a m;omega
  obtain ⟨a,c,d⟩ := rebuild_spec ok (Nat.le_max_right 3 _) l
  refine ⟨a,c,?_⟩
  unfold compress seedHeight compHeight
  omega

theorem compress_total (ok : p.accepts R [rhs Search.total] = true) :
    let q := p.compress R [rhs Search.total]
    q.accepts R [rhs Search.total] = true ∧ q.cutRank = 0 ∧ q.seedHeight ≤ p.compHeight :=
  compress_spec ok (by intro a h;rw [List.mem_singleton] at h;subst a;decide)

theorem compress_word {e : Nat} (ok : p.accepts R (question e) = true) :
    let q := p.compress R (question e)
    q.accepts R (question e) = true ∧ q.cutRank = 0 ∧ q.seedHeight ≤ p.compHeight :=
  compress_spec ok (by
    intro a h
    rw [question,List.mem_singleton] at h
    rw [h]
    exact (by decide : 3 ≤ 4))

end Proof
end FiniteCopy
