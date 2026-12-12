import PivotClosed
import PivotArrayWF

/-! A consistency proof through the well-order of generated arrays.
The reduction itself does not need a dummy challenge or its predicate. -/
namespace FiniteCopy.Proof
open Matrix YesMetaZFC.BMS

def emptyLabel (R : Arithmetic) (p : Proof) (n : Nat) :=
  play (seed p.seedHeight) (p.stage R n).digits

variable {R : Arithmetic} {p : Proof}

theorem empty_bound (ok : p.accepts R [] = true) (n : Nat) :
    Generated (p.emptyLabel R n) ∧ p.emptyLabel R n ≠ [] ∧
    Matrix.Lex (p.emptyLabel R n) (seed p.seedHeight) := by
  obtain ⟨path,f,_,_,_,_,lt⟩ := empty_descent ok n
  have d := from_seed path
  exact ⟨⟨p.seedHeight,_,rfl⟩,d.ne,
    lex_of_below f (Graph.clique_forest _ _) d.choose_spec (seed_display _) lt⟩

theorem empty_step (ok : p.accepts R [] = true) (n : Nat) :
    let M := p.emptyLabel R n
    let N := p.emptyLabel R (n+1)
    let d := Closed.segment (p.task R) (p.stage R n)
    d ≠ [] ∧ play M d = N ∧ Earlier N M := by
  obtain ⟨path,f,ne,eq,step,lt,_⟩ := empty_descent ok n
  have m := from_seed path
  have s := empty_descent ok (n+1)
  have t := from_seed s.1
  refine ⟨ne,?_,(empty_bound ok _).1,(empty_bound ok _).1,?_⟩
  · unfold emptyLabel
    rw [eq,play_append]
  exact (shows_iff (step.forest f) f t m).mpr lt

/-- This implication uses well-foundedness only along a single closed,
deterministically computed sequence of finite matrices. -/
theorem empty_reduction (no : ¬∀ n,
    Earlier (p.emptyLabel R (n+1)) (p.emptyLabel R n)) : p.accepts R [] ≠ true :=
  fun ok => no fun n => (empty_step ok n).2.2

/-- Relative to the arithmetic structure's displayed law for its numerical
equations, the Boolean checker rejects every empty-conclusion tree. -/
theorem consistency (R : Arithmetic) (p : Proof) : p.accepts R [] = false := by
  have h : p.accepts R [] ≠ true :=
    empty_reduction (no_descent Matrix.wellFounded (p.emptyLabel R))
  exact Bool.eq_false_iff.mpr h

end FiniteCopy.Proof
