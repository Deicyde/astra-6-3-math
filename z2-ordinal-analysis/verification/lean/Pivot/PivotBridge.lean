import PivotTotality

/-! The only set used in passing to pathlessness is
Z(i) iff the address of (n,i) is in the putative closed set Y. -/
namespace FiniteCopy
open Term Formula Challenge Comprehension

theorem Proof.parts {R : Arithmetic} {Γ : Sequent} {p : Proof}
    (pr : p.accepts R Γ = true) : p.check R = true ∧ p.conclusion R = Γ := by
  simpa only [Proof.accepts,Bool.and_eq_true,decide_eq_true_eq] using pr

namespace Search
variable {R : Arithmetic}

def between : Sequent :=
  [lhs (stop (var 1) (var 0)),lhs (yn 2 (add (lit 0) (var 1))),lhs (always 2)]

def family := yn 3 (addr (var 2) (var 0))

def reach : Proof :=
  let Γ := SQ.comp between family
  let X : SetExp Unit := .var 0
  let t := var 1
  .comp between family (.ind Γ X t
    (.select (SQ.base Γ X) [2,4,0] baseProof)
    (.select (SQ.step Γ X) [2,0,6,3,1] successor)
    (.select (SQ.goal Γ X t) [1,0,5,3] finish))

set_option maxRecDepth 3000 in
theorem reach_ok (q : Equations R) : reach.accepts R between = true := by
  obtain ⟨a,b⟩ := Proof.parts (base_ok q)
  obtain ⟨c,d⟩ := Proof.parts (successor_ok q)
  obtain ⟨e,f⟩ := Proof.parts (finish_ok q)
  simp only [reach,Proof.accepts,a,b,c,d,e,f,Proof.check,Bool.and_eq_true,
    decide_eq_true_eq]
  all_goals repeat' first | rfl | apply decide_eq_true | constructor

def useTotal : Proof :=
  let Y := yn 1 (add (lit 0) (var 0))
  let Γ : Sequent := [lhs Y,lhs (always 1)]
  .negL Γ noneAt truth (.numberOnly (var 0))
    (.negR Γ (stop (var 1) (var 0)) truth
      (.select (SQ.body Γ (stop (var 1) (var 0)) truth) [0,2,3] reach))
    (.refl Γ (lit 0))

def close : Proof :=
  let Y := yn 0 (lit 0)
  let Γ : Sequent := [lhs Y,lhs (always 0),lhs total]
  let s := add (lit 0) (var 0)
  .select [lhs total,rhs (word 0)] [1,0]
    (.negR [lhs total] Y (hBody 0)
      (.select Γ [1,0,1,2]
        (.negL Γ (yn 1 (var 0)) (jBody 0) (.numberOnly (lit 0))
          (.select (rhs Y :: Γ) [1,0] (.ident [] Y))
          (.negR Γ (legal 0 s) (yn 1 s)
            (.select (SQ.body Γ (legal 0 s) (yn 1 s)) [4,1,3] useTotal)))))

set_option maxRecDepth 3000 in
theorem close_ok (q : Equations R) :
    close.accepts R (lhs total :: question 0) = true := by
  obtain ⟨a,b⟩ := Proof.parts (reach_ok q)
  simp only [close,useTotal,Proof.accepts,a,b,Proof.check,Bool.and_eq_true,
    decide_eq_true_eq]
  all_goals repeat' first | rfl | apply decide_eq_true | constructor

end Search
open Search

def Proof.toSearch (p : Proof) :=
  Proof.cut (question 0) total (.select (rhs total :: question 0) [0] p) close

theorem Proof.toSearch_ok {R : Arithmetic} {p : Proof} (q : Equations R)
    (pr : p.accepts R [rhs total] = true) : p.toSearch.accepts R (question 0) = true := by
  obtain ⟨a,b⟩ := parts pr
  obtain ⟨c,d⟩ := parts (close_ok q)
  simp only [toSearch,Proof.accepts,a,b,c,d,Proof.check,Bool.and_eq_true,
    decide_eq_true_eq]
  all_goals repeat' first | rfl | apply decide_eq_true | constructor

theorem Proof.toSearch_height (p : Proof) : p.toSearch.seedHeight = p.seedHeight := by
  have h : Search.close.rows ≤ 5 := by decide
  change max 5 (max 4 (max p.rows Search.close.rows)) + 2 = max 5 p.rows + 2
  omega

end FiniteCopy
