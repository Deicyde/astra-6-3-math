import PivotFragment

/-! Every sequent visited by the finite analytic derivation stays
within the indicated fragment. The two exceptional forms have
opposite signs. A left definition is never a right definition. -/
namespace FiniteCopy
open Formula Comprehension

namespace Formula
variable {n : Nat} {A B : Source}

theorem ColumnAt.operands (h : ColumnAt n (neg A B)) : ColumnAt n A ∧ ColumnAt n B := by
  cases h with
  | base h =>
    rw [arithmetic] at h
    exact ⟨.base h.2.1,.base h.2.2⟩
  | row h _ => exact ⟨h.mono,.base trivial⟩

def OnLeft (n : Nat) (D : Source) :=
  ColumnAt n D ∨ ∃ A B, ColumnAt n A ∧ ColumnAt n B ∧ D = neg A B.kont

def OnRight (n : Nat) (D : Source) :=
  ColumnAt n D ∨ ∃ A, ColumnAt n A ∧ D = A.kont

theorem OnLeft.map (h : OnLeft n A) (s : Ren) : OnLeft n (A.sub s) := by
  rcases h with a|⟨C,D,c,d,rfl⟩
  · exact .inl (a.map s)
  rw [sub,kont_sub]
  exact .inr ⟨_,_,c.map _,d.map _,rfl⟩

theorem OnRight.map (h : OnRight n A) (s : Ren) : OnRight n (A.sub s) := by
  rcases h with a|⟨C,c,rfl⟩
  · exact .inl (a.map s)
  rw [kont_sub]
  exact .inr ⟨_,c.map _,rfl⟩

theorem OnLeft.operands (h : OnLeft n (neg A B)) : OnRight n A ∧ OnRight n B := by
  rcases h with a|⟨C,D,c,d,e⟩
  · exact ⟨.inl a.operands.1,.inl a.operands.2⟩
  cases e
  exact ⟨.inl c,.inr ⟨_,d,rfl⟩⟩

theorem OnRight.operands (h : OnRight n (neg A B)) : ColumnAt n A ∧ ColumnAt n B := by
  rcases h with a|⟨C,c,e⟩
  · exact a.operands
  unfold kont at e
  cases e
  exact ⟨c.map _,.base trivial⟩

theorem ColumnAt.instance_at (h : ColumnAt n A) : ColumnAt n (instanceAt A) :=
  ((h.map (Sub.wk Unit).lift).map (Sub.wk Unit).lift).map _

end Formula

namespace Fragment

def admissible (n : Nat) (u : Signed) : Prop :=
  match u.side with
  | .left => OnLeft n u.formula
  | .right => OnRight n u.formula

def Fits (n : Nat) (Γ : Sequent) := ∀ u ∈ Γ, admissible n u

variable {n : Nat} {A B D : Source} {Γ Δ : Sequent} {u : Signed}

theorem Fits.cons (t : Fits n Γ) (h : admissible n u) : Fits n (u::Γ) :=
  List.forall_mem_cons.mpr ⟨h,t⟩

theorem Fits.append (s : Fits n Γ) (t : Fits n Δ) : Fits n (Γ ++ Δ) :=
  List.forall_mem_append.mpr ⟨s,t⟩

theorem Fits.raised (t : Fits n Γ) : Fits n Γ.lift := by
  rintro a h
  obtain ⟨⟨d,A⟩,m,rfl⟩ := List.mem_map.mp h
  cases d
  · exact OnLeft.map (A := A) (n := n) (t _ m) raiseOne
  exact OnRight.map (A := A) (n := n) (t _ m) raiseOne

theorem Fits.body (t : Fits n Γ) (h : rhs (neg A B) ∈ Γ) :
    Fits n (SQ.body Γ A B) := by
  have u : OnRight n (neg A B) := t _ h
  exact (t.raised.cons (u := lhs B) (Or.inl u.operands.2)).cons (Or.inl u.operands.1)

theorem Fits.left (t : Fits n Γ) (h : lhs (neg A B) ∈ Γ) (p : PairArg Unit) :
    Fits n (rhs (A.inst p)::Γ) ∧ Fits n (rhs (B.inst p)::Γ) := by
  have u : OnLeft n (neg A B) := t _ h
  exact ⟨t.cons (u.operands.1.map (Sub.single p)),t.cons (u.operands.2.map (Sub.single p))⟩

theorem Fits.section (t : Fits n Γ) (h : ColumnAt n D) : Fits n (SQ.comp Γ D) := by
  have m : ColumnAt n member := .base trivial
  have f : OnLeft n (forward D) := Or.inr ⟨_,_,m,h.instance_at,rfl⟩
  have b : OnLeft n (backward D) := Or.inr ⟨_,_,h.instance_at,m,rfl⟩
  exact (t.raised.cons (u := lhs (backward D)) b).cons f

theorem atom (d : Side) (x : Term) (Y : SetExp Unit) : admissible n ⟨d,mem x Y⟩ := by
  cases d <;> exact Or.inl (ColumnAt.base (n := n) (A := mem x Y) trivial)

end Fragment
end FiniteCopy
