import PivotAnalytic

/-! Scan every context of the cut-free output. Leaf certificates
only derive atoms. A bound on the column grammar is independent
of the number and the complexity of the input cuts. -/
namespace FiniteCopy
open Formula Fragment

variable {R : Arithmetic} {k : ScopeLimit} {n : Nat}

/-- Concatenate the signed sequents at all nodes, with multiplicity. -/
def CutFree.visited {Γ : Sequent} (u : CutFree R k Γ) : Sequent :=
  Γ ++ match u with
  | .done .. | .zero .. => []
  | .right _ _ v | .comp _ _ _ v => v.visited
  | .left _ _ _ v w => v.visited ++ w.visited
  | .ind _ _ v w z => v.visited ++ (w.visited ++ z.visited)
termination_by structural u

theorem CutFree.analytic {Γ : Sequent} (u : CutFree R k Γ)
    (c : ∀ D, k.allows D → ColumnAt n D) (t : Fragment.Fits n Γ) :
    Fragment.Fits n u.visited := by
  induction u with
  | done | zero => rw [visited,List.append_nil];exact t
  | right h _ _ ih => rw [visited];exact t.append (ih (t.body h))
  | left h _ a _ _ ih jh =>
    rw [visited]
    have s := t.left h a
    exact t.append ((ih s.1).append (jh s.2))
  | comp D _ m _ ih => rw [visited];exact t.append (ih (t.section (c D m)))
  | ind Y a _ _ _ i j l =>
    rw [visited]
    have b := i (t.cons (atom .right (.lit 0) Y))
    have s := j ((t.raised.cons (atom .right (.succ (.var 0)) Y.bump)).cons
      (atom .left (.var 0) Y.bump))
    have g := l (t.cons (atom .left a Y))
    exact t.append (b.append (s.append g))

variable {Γ : Sequent} {p : Proof}

theorem Proof.analytic (h : p.accepts R Γ = true)
    (c : ∀ A ∈ p.instances, SectionAt n A) (t : Fragment.Fits n Γ) :
    Fragment.Fits n (Proof.eliminateExact h).visited := by
  refine CutFree.analytic _ ?_ t
  rintro _ ⟨D,m,s,rfl⟩
  exact (c D m).1.map s.lift

/-- Every tested formula is either a column or a single exceptional
form with the indicated polarity. -/
theorem Proof.tests (h : p.accepts R Γ = true)
    (c : ∀ A ∈ p.instances, SectionAt n A)
    (t : ∀ a ∈ Γ, ColumnAt n a.formula)
    {a : Signed} (z : a ∈ (Proof.eliminateExact h).visited) :
    admissible n a := by
  refine Proof.analytic h c ?_ a z
  rintro ⟨d,A⟩ m
  cases d <;> exact Or.inl (t _ m)

end FiniteCopy

#print axioms FiniteCopy.Proof.tests
