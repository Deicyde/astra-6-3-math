import PivotBudgeted

/-! A complexity lower bound for comprehension. Number quantifiers and
Boolean connectives outside the first genuine set binder cost at most
two, independently of their number, position and depth. -/
namespace FiniteCopy
open Formula

inductive Inside : Source → Source → Prop
  | self (A) : Inside A A
  | left {A B C} : Inside A B → Inside A (neg B C)
  | right {A B C} : Inside A C → Inside A (neg B C)

theorem Formula.is_root {D E : Source} (m : E ∈ D.roots) :
    Inside E D ∧ ∃ A B, E = neg A B ∧ binds A B = true := by
  induction D with
  | eqn | mem => exact False.elim (List.not_mem_nil m)
  | neg A B ia ib =>
    rw [roots] at m
    split at m
    · next v =>
      rw [List.mem_singleton] at m
      subst E
      exact ⟨.self _,_,_,rfl,v⟩
    rcases List.mem_append.mp m with e|e
    · exact ⟨(ia e).1.left,(ia e).2⟩
    exact ⟨(ib e).1.right,(ib e).2⟩

theorem Formula.no_set {D : Source}
    (arith : ∀ A B, Inside (neg A B) D → binds A B = false) : D.roots = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro E h
  obtain ⟨i,A,B,rfl,e⟩ := is_root h
  rw [arith _ _ i] at e
  contradiction

namespace Proof

def Expense (p : Proof) (k : Nat) := ∀ D ∈ p.instances, D.fee ≤ k

def charge : List Source → Nat
  | [] => 3
  | D::u => max D.fee (charge u)

def gateHeight (p : Proof) := charge p.instances + 4

variable {R : Arithmetic} {a h k : Nat} {p : Proof} {Γ : Sequent}
  {g : Nat → Nat} {b : Nat → Nat → Nat}

theorem charge_spec (u : List Source) :
    charge u ≤ k ↔ 3 ≤ k ∧ ∀ D ∈ u, D.fee ≤ k := by
  induction u with
  | nil => simp [charge]
  | cons D u ih =>
    rw [charge,Nat.max_le,ih,List.forall_mem_cons]
    exact and_left_comm

theorem Expense.limit (l : 3 ≤ k) (q : Expense p k) : p.gateHeight ≤ k+4 :=
  Nat.add_le_add_right ((charge_spec _).mpr ⟨l,q⟩) 4

theorem paid (p : Proof) : 3 ≤ charge p.instances ∧ Expense p (charge p.instances) :=
  (charge_spec _).mp (Nat.le_refl _)

def Expense.supply (q : Expense p k) (l : Coordinates.Laws R) : Supply R k p.instances :=
  fun D m => Provides.byFee l D (q D m)

theorem Expense.extend (q : Expense p k) (a : Nat) : Expense (Expand.tree a p) k := by
  intro D m
  rw [Expand.instances] at m
  obtain ⟨u,e,rfl⟩ := List.mem_map.mp m
  rw [Expand.fee]
  exact q u e

def pay (ok : p.accepts R Γ = true) (l : Coordinates.Laws R)
    (small : ∀ z ∈ Γ, z.formula.rank ≤ 4) : Tiny R (charge p.instances) Γ :=
  applyTables ok ((paid p).2.supply l)
    (fun z m => by have := (paid p).1;have := small z m;omega)

theorem gate_bound (v : R.lang.Primitive) (s : Binary (R.lang.aux a))
    (ok : p.accepts R [rhs (asksZero a)] = true) :
    ClockBound p.gateHeight (R.lang.aux a) := by
  apply bounded_by_tables v s ok (paid p).1
  rw [←Expand.instances]
  exact ((paid p).2.extend _).supply (Expand.projections _ _)

theorem gate_extract (v : R.lang.Primitive) (s : Binary (R.lang.aux a))
    (ok : p.accepts R [rhs (asksZero a)] = true) (post : PR2 Nat.succ b)
    (r : ∀ n i, FirstOf (R.lang.aux a) n i → g n = b n i) : PR (duration p.gateHeight) g :=
  (gate_bound v s ok).pr (v.eval (.const (a+5)) Built.index Built.prev) post r

theorem need_root (high : 7 ≤ h) (q : h < p.gateHeight) :
    ∃ D ∈ p.instances, ∃ E ∈ D.roots, h ≤ E.rank+4 := by
  apply Classical.byContradiction
  intro no
  have l : Expense p (h-4) := by
    intro D m
    apply (D.roots_spec (by omega : 2 ≤ h-4)).mpr
    intro E e
    have t : ¬ h ≤ E.rank+4 := fun y => no ⟨D,m,E,e,y⟩
    omega
  have := l.limit (by omega)
  omega

/-- A positive height obstruction inside an actual comprehension formula
of the original proof. A witness consists of a genuine binding node and
a lower bound on the syntax tree rooted at that node. -/
theorem necessary_set_binder (v : R.lang.Primitive) (s : Binary (R.lang.aux a))
    (ok : p.accepts R [rhs (asksZero a)] = true)
    (spec : ∀ n i, R.lang.aux a n i = 0 → EmptyAt h n i) (high : 7 ≤ h) :
    ∃ D ∈ p.instances, ∃ A B, Inside (neg A B) D ∧ binds A B = true ∧
      h ≤ (neg A B).rank + 4 := by
  obtain ⟨D,m,E,e,t⟩ := need_root high ((gate_bound v s ok).barrier spec)
  obtain ⟨i,A,B,rfl,r⟩ := is_root e
  exact ⟨D,m,A,B,i,r,t⟩

theorem arith_bound (v : R.lang.Primitive) (s : Binary (R.lang.aux a))
    (ok : p.accepts R [rhs (asksZero a)] = true)
    (arith : ∀ D ∈ p.instances, ∀ A B, Inside (neg A B) D → binds A B = false) :
    ClockBound 7 (R.lang.aux a) := by
  apply (gate_bound v s ok).higher
  apply Expense.limit (k := 3) (Nat.le_refl _)
  intro D m
  rw [Formula.roots_spec _ (by decide : 2 ≤ 3),no_set (arith D m)]
  simp

end Proof
end FiniteCopy
