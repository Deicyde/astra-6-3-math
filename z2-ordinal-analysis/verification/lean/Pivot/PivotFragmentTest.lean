import PivotVisited
import PivotCutTests

/-! The left premise of a principal cut constructs a set by a
two-row definition. Its parameter is not supplied until the right
premise instantiates the cut. Both directions of the definition
are used. -/
namespace FiniteCopy.Example.Project
open Formula Comprehension Term

def body (t : Term) : Source := neg (mem t (.var 2)) (mem (.var 3) (.var 1))
def matrix (t : Term) : Source := neg (neg (body t) truth) truth
def D := matrix (.var 4)

theorem allowed : SectionAt 2 D := by
  refine ⟨ColumnAt.row (ColumnAt.row (ColumnAt.base ?_) ?_) ?_,?_⟩
  · exact ⟨rfl,trivial,trivial⟩
  all_goals rfl

def F := forward D
def G := backward D
def A := neg F G
def arg (i : Nat) : PairArg Unit := .numberOnly (.lit i)
def claim (i : Nat) : Sequent := [lhs (A.inst (arg i))]

def producer (i : Nat) : Proof :=
  let Γ := claim i
  let Θ := SQ.body Γ A truth
  let Δ := [lhs F,lhs G,lhs truth] ++ Γ.lift.lift
  .negR Γ A truth (.comp Θ D
    (.select (SQ.comp Θ D) [2,0,1,3,4]
      (.negL Δ (F.sub raiseOne.lift) (G.sub raiseOne.lift) fresh
        (.select (rhs F::Δ) [1,0] (.ident [] F))
        (.select (rhs G::Δ) [2,0] (.ident [] G)))))

def proof (i : Nat) : Proof :=
  let Γ := claim i
  let a := A.inst (arg i)
  .cut Γ (neg A truth) (producer i)
    (.negL Γ A truth (arg i)
      (.select (rhs a::Γ) [1,0] (.ident [] a)) (.refl Γ (.lit 0)))

set_option maxRecDepth 8000 in
theorem checked : (proof 37).accepts R (claim 37) = true := by decide

def result := Proof.eliminateExact checked

def report : Nat × Nat × Bool × Bool × Bool :=
  (result.length, result.matrices.length,
   result.matrices.contains (matrix (.lit 37)), result.matrices.contains D,
   result.read.accepts R (claim 37))

#eval report

end FiniteCopy.Example.Project
