import PivotMatrixOrder
import PivotWellFounded

/-! The exact arrays given by folding the upstream BM4 expansion function
over the digits of the reduction. -/
namespace FiniteCopy

def Matrix.Generated (M : YesMetaZFC.BMS.BMSArray) :=
  ∃ h u, Matrix.play (YesMetaZFC.BMS.seed h) u = M

namespace Proof
open Matrix YesMetaZFC.BMS

def matrix (R : Arithmetic) (e : Nat) (p : Proof) (w : List Nat) :=
  play (seed p.seedHeight) (p.read R e w).digits

variable {R : Arithmetic} {e i : Nat} {p : Proof} {w : List Nat}

theorem matrix_generated (R : Arithmetic) (e : Nat) (p : Proof) (w : List Nat) :
    Matrix.Generated (p.matrix R e w) := ⟨p.seedHeight,_,rfl⟩

theorem matrix_shows (ok : p.accepts R (question e) = true)
    (leg : History.Legal R.lang e w) :
    Shows (p.label R e w) (p.matrix R e w) :=
  from_seed (label_ok ok leg).1

theorem matrix_bound (ok : p.accepts R (question e) = true)
    (leg : History.Legal R.lang e w) :
    Matrix.Generated (p.matrix R e w) ∧ p.matrix R e w ≠ [] ∧
    Lex (p.matrix R e w) (seed p.seedHeight) :=
  let h := label_ok ok leg
  let s := matrix_shows ok leg
  ⟨matrix_generated _ _ _ _,s.ne,lex_of_below h.2.1 (Graph.clique_forest _ _)
    s.choose_spec (seed_display _) h.2.2⟩

/-- The emitted digits use the reference definition of expansion, including
its zero-row trim. The comparison inspects only the resulting integer arrays. -/
theorem bm4_descent (ok : p.accepts R (question e) = true)
    (leg : History.Legal R.lang e (w++[i])) :
    let M := p.matrix R e w
    let N := p.matrix R e (w++[i])
    let d := p.issued R e w i
    Matrix.Generated M ∧ Matrix.Generated N ∧ N ≠ [] ∧
    d ≠ [] ∧ play M d = N ∧ Lex N M ∧ Lex M (seed (max 5 p.rows + 2)) := by
  have pr := (History.legal_snoc.mp leg).1
  have a := matrix_bound ok pr
  have b := matrix_bound ok leg
  obtain ⟨_,f,ne,path,_,lt,_⟩ := descent ok leg
  refine ⟨a.1,b.1,b.2.1,ne,?_,?_,a.2.2⟩
  · unfold matrix
    rw [path,play_append]
  exact (shows_iff (label_ok ok leg).2.1 f (matrix_shows ok leg) (matrix_shows ok pr)).mpr lt

end Proof
end FiniteCopy
