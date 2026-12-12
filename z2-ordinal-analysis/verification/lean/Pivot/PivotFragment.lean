import PivotShape

/-! The fragment with an arithmetic matrix preceded by at most n
unary complemented row projections. Number and row binders are
implemented by paired binders with one unused component. -/
namespace FiniteCopy
open Formula

namespace Formula

def arithmetic : Source → Prop
  | eqn .. | mem .. => True
  | neg A B => binds A B = false ∧ A.arithmetic ∧ B.arithmetic

theorem arithmetic_sub (A : Source) (s : Ren) :
    (A.sub s).arithmetic ↔ A.arithmetic := by
  induction A generalizing s with
  | eqn | mem => exact Iff.rfl
  | neg A B ha hb =>
    rw [sub,arithmetic,arithmetic,binds,binds,uses_sub _ (Retains.zero s),
      uses_sub _ (Retains.zero s),ha,hb]

inductive ColumnAt : Nat → Source → Prop
  | base {n : Nat} {A : Source} (h : A.arithmetic) : ColumnAt n A
  | row {n : Nat} {A : Source} (h : ColumnAt n A) (d : A.mentions 0 = false) :
      ColumnAt (n+1) (neg A truth)

variable {n : Nat} {A : Source}

theorem ColumnAt.map (h : ColumnAt n A) (s : Ren) : ColumnAt n (A.sub s) := by
  induction h generalizing s with
  | base h => exact .base ((arithmetic_sub _ _).mpr h)
  | row _ d ih =>
    exact .row (ih s.lift) (by rw [mentions_sub _ (KeepsNumber.zero s),d])

theorem ColumnAt.mono (h : ColumnAt n A) : ColumnAt (n+1) A := by
  induction h with
  | base h => exact .base h
  | row _ d ih => exact .row ih d

/-- The formula used for a section has one designated free number slot.
Its paired row slot is unused. -/
def SectionAt (n : Nat) (A : Source) := ColumnAt n A ∧ A.uses 0 = false

theorem SectionAt.map (h : SectionAt n A) (s : Ren) : SectionAt n (A.sub s.lift) :=
  ⟨h.1.map _, by rw [uses_sub _ (Retains.zero s),h.2]⟩

end Formula

variable {R : Arithmetic} {k : ScopeLimit} {Γ : Sequent} {p : Proof} {n : Nat} {D : Source}

def CutFree.matrices {Γ : Sequent} (u : CutFree R k Γ) : List Source :=
  match u with
  | .done .. | .zero .. => []
  | .right _ _ v => v.matrices
  | .left _ _ _ v w => v.matrices ++ w.matrices
  | .comp D _ _ v => D :: v.matrices
  | .ind _ _ v w z => v.matrices ++ (w.matrices ++ z.matrices)
termination_by structural u

theorem CutFree.allowed (u : CutFree R k Γ) : ∀ D ∈ u.matrices, k.allows D := by
  induction u <;> simp_all only [matrices,List.forall_mem_cons,List.forall_mem_append] <;> simp

theorem Proof.matrix_origin (h : p.accepts R Γ = true)
    (m : D ∈ (Proof.eliminateExact h).matrices) :
    ∃ M ∈ p.instances, ∃ s : Ren, D = M.sub s.lift :=
  (Proof.eliminateExact h).allowed D m

theorem Proof.matrix_shape (h : p.accepts R Γ = true)
    (m : D ∈ (Proof.eliminateExact h).matrices) :
    ∃ M ∈ p.instances, D.shape = M.shape := by
  obtain ⟨M,a,s,rfl⟩ := matrix_origin h m
  exact ⟨M,a,shape_sub _ _⟩

theorem Proof.matrix_column (h : p.accepts R Γ = true)
    (c : ∀ A ∈ p.instances, SectionAt n A)
    (m : D ∈ (Proof.eliminateExact h).matrices) : SectionAt n D := by
  obtain ⟨M,a,s,rfl⟩ := matrix_origin h m
  exact (c M a).map s

theorem Proof.read_column (h : p.accepts R Γ = true)
    (c : ∀ A ∈ p.instances, SectionAt n A)
    (m : D ∈ (Proof.eliminateExact h).read.instances) : SectionAt n D := by
  obtain ⟨M,a,s,rfl⟩ := read_origin h m
  exact (c M a).map s

end FiniteCopy

#print axioms FiniteCopy.Proof.matrix_origin
#print axioms FiniteCopy.Proof.matrix_shape
#print axioms FiniteCopy.Proof.matrix_column
#print axioms FiniteCopy.Proof.read_column
