import PivotReadback
import PivotExample

/-! Executable examples including a principal equation used to rewrite
a nontrivial term, a transport below a quantifier, and a high cut. -/
namespace FiniteCopy

def Fact.length {R Γ A} (f : Fact R Γ A) : Nat :=
  match f with
  | .use .. | .refl .. | .equation .. => 1
  | .cancel e => 1 + length e
  | .replace _ _ e p => 1 + length e + length p
termination_by structural f

def CutFree.length {R k Γ} (p : CutFree R k Γ) : Nat :=
  match p with
  | .done _ f => 1 + f.length
  | .zero f => 1 + f.length
  | .right _ _ q => 1 + length q
  | .left _ _ _ q r => 1 + length q + length r
  | .comp _ _ _ q => 1 + length q
  | .ind _ _ u v w => 1 + length u + length v + length w
termination_by structural p

def Proof.cuts : Proof → Nat
  | .ident .. | .refl .. | .defn .. | .zero .. | .inj .. => 0
  | .select _ _ p | .negR _ _ _ p | .comp _ _ p | .subst _ _ _ _ _ p => p.cuts
  | .cut _ _ p q => 1 + p.cuts + q.cuts
  | .negL _ _ _ _ p q => p.cuts + q.cuts
  | .ind _ _ _ b s g => b.cuts + s.cuts + g.cuts

namespace Example
open Formula Term

def lhsTerm := app 5 (lit 0) (lit 0)
def hole : Source := eqn (succ (var 0)) (succ (lit 0))
def finalEq : Source := eqn (succ lhsTerm) (succ (lit 0))

def eqCase : Proof :=
  .cut [rhs finalEq] (eqn lhsTerm (lit 0))
    (.defn [rhs finalEq] 0 [lit 0])
    (.subst [] .right hole lhsTerm (lit 0) (.refl [] (succ (lit 0))))

theorem eq_ok : eqCase.accepts R [rhs finalEq] = true := by decide

def testBody : Source := .neg (.eqn (.var 1) (.lit 0)) .truth
def transport (A : Source) : Proof :=
  .subst [lhs (A.inst (.numberOnly (lit 0)))] .right A lhsTerm (lit 0)
    (.select [rhs (A.inst (.numberOnly (lit 0))),lhs (A.inst (.numberOnly (lit 0)))]
      [1,0] (.ident [] (A.inst (.numberOnly (lit 0)))))

theorem sub_ok : (transport testBody).check R = true := by decide

def runNormal {R : Arithmetic} {Γ : Sequent} {p : Proof} (h : p.accepts R Γ = true) :
    Nat × Nat × Nat × Bool :=
  let n := Proof.eliminate h
  (p.cuts, p.cutRank, n.length, n.read.accepts R Γ)

def binderRun := runNormal (p := transport testBody) (R := R)
  (Γ := (transport testBody).conclusion R) (by decide)

def highRun (n : Nat) := runNormal (Proof.toSearch_ok (Expand.equations R 0)
    (Proof.extended (still_checked n)))

#eval runNormal eq_ok
#eval binderRun
#eval highRun 17
end Example
end FiniteCopy
