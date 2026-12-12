import PivotTable

/-! A dummy set binder carries no projective cost. The test is
syntactic and invariant under parameter instantiation. -/
namespace FiniteCopy
open Formula

def Formula.uses : Source → Nat → Bool
  | eqn .., _ => false
  | mem _ X, j => decide (X = .var j)
  | neg A B, j => A.uses (j+1) || B.uses (j+1)

def Formula.binds (A B : Source) := A.uses 0 || B.uses 0

def Formula.fee : Source → Nat
  | eqn .. | mem .. => 1
  | neg A B => if binds A B then (neg A B).rank+1 else max 2 (max A.fee B.fee)

def Formula.roots : Source → List Source
  | eqn .. | mem .. => []
  | neg A B => if binds A B then [neg A B] else A.roots ++ B.roots

def ExceptSet (s t : Ren) (j : Nat) :=
  s.num = t.num ∧ ∀ i, i ≠ j → s.set i = t.set i

def Retains (s : Ren) (j : Nat) :=
  ∀ i, s.set i = .var j ↔ i = j

variable {s t : Ren} {i j k : Nat}

theorem ExceptSet.raise (d : ExceptSet s t j) : ExceptSet s.lift t.lift (j+1) := by
  refine ⟨funext ?_,?_⟩
  · rintro (_|n)
    · rfl
    change (s.num n).bump = (t.num n).bump
    rw [d.1]
  rintro (_|n) h
  · rfl
  change (s.set n).bump = (t.set n).bump
  rw [d.2 n (by omega)]

theorem Retains.zero (s : Ren) : Retains s.lift 0 := by
  rintro (_|n)
  · exact iff_of_true rfl rfl
  change (s.set n).bump = .var 0 ↔ _
  cases s.set n <;> simp [SetExp.bump]

theorem Retains.raise (d : Retains s j) : Retains s.lift (j+1) := by
  rintro (_|n)
  · simp [Sub.lift]
  change (s.set n).bump = .var (j+1) ↔ _
  rw [Nat.succ.injEq,←d n]
  cases s.set n <;> simp [SetExp.bump]

theorem Formula.unused (A : Source) (d : ExceptSet s t j) (h : A.uses j = false) :
    A.sub s = A.sub t := by
  induction A generalizing s t j with
  | eqn => rw [sub,sub,d.1]
  | mem x X =>
    rw [sub,sub,d.1]
    cases X with
    | const a => exact congrArg (fun z => mem (x.sub t.num) (.const z)) (Subsingleton.elim _ _)
    | var n =>
      simp only [uses,decide_eq_false_iff_not,SetExp.var.injEq] at h
      rw [SetExp.sub,SetExp.sub,d.2 n h]
  | neg A B ia ib =>
    simp only [uses,Bool.or_eq_false_iff] at h
    rw [sub,sub,ia d.raise h.1,ib d.raise h.2]

theorem Formula.ignore (A : Source) (p : PairArg Unit) (s : Ren) (h : A.uses 0 = false) :
    A.sub (Sub.put p s) = A.sub (Sub.put (.numberOnly p.number) s) := by
  apply A.unused _ h
  refine ⟨rfl,?_⟩
  rintro (_|n) m
  · exact False.elim (m rfl)
  rfl

theorem Formula.uses_sub (A : Source) (d : Retains s j) : (A.sub s).uses j = A.uses j := by
  induction A generalizing s j with
  | eqn => rfl
  | mem x X =>
    cases X with
    | const => simp [sub,uses,SetExp.sub]
    | var n => simp [sub,uses,SetExp.sub,d n]
  | neg A B ia ib => rw [sub,uses,uses,ia d.raise,ib d.raise]

theorem Formula.fee_sub (A : Source) (s : Ren) : (A.sub s).fee = A.fee := by
  induction A generalizing s with
  | mem | eqn => rfl
  | neg A B ia ib =>
    rw [sub,fee,fee,binds,binds,uses_sub _ (Retains.zero s),uses_sub _ (Retains.zero s),
      ←sub,rank_sub,ia,ib]

theorem Expand.uses (a : Nat) (A : Source) (j : Nat) : (form a A).uses j = A.uses j := by
  induction A generalizing j <;> simp_all only [form,Formula.uses]

theorem Expand.fee (a : Nat) (A : Source) : (form a A).fee = A.fee := by
  induction A with
  | mem | eqn => rfl
  | neg A B ia ib => rw [form,Formula.fee,Formula.fee,binds,binds,uses,uses,←form,form_rank,ia,ib]

theorem Formula.roots_spec (A : Source) (b : 2 ≤ k) :
    A.fee ≤ k ↔ ∀ D ∈ A.roots, D.rank+1 ≤ k := by
  induction A with
  | mem | eqn => simp [fee,roots];omega
  | neg A B ia ib =>
    rw [fee,roots]
    split
    · simp
    simp only [Nat.max_le,List.forall_mem_append,ia,ib,b,true_and]

end FiniteCopy
