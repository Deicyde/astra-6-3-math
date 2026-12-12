import PivotDescent

/-! A fixed sequent derivation turning ∀n ∃t b(n,t)=0 into the
pathlessness challenge. It introduces a single set, defined by an atom.
The address of the initial request is 0. Subsequent letters have no effect
on the first coordinate and increment the second one. -/
namespace FiniteCopy
namespace Search
open Term Formula Challenge Comprehension

def addr (n t : Term) := app 5 n t
def flag (n t : Term) := app 6 n t
def stop (n t : Term) : Source := eqn (flag n t) (lit 0)
def testAt (x : Term) := app 4 (lit 0) x
def noneAt : Source := neg (stop (var 1) (var 0)) truth
def total : Source := neg noneAt truth

def origin := (add (lit 0) (var 0), addr (var 0) (lit 0))
def advance := (add (addr (var 0) (var 1)) (var 2),addr (var 0) (var 1).succ)
def unitEq := (lit 1,(lit 0).succ)
def inspect := (testAt (addr (var 0) (var 1).succ),flag (var 0) (var 1))
def launch := (testAt (addr (var 0) (lit 0)),lit 1)

/-- The five equations on the extra symbols suffice. There is no appeal
to any property of the running test in the derivation. -/
structure Equations (R : Arithmetic) : Prop where
  start : R.ax 0 = origin
  step : R.ax 1 = advance
  one : R.ax 2 = unitEq
  look : R.ax 3 = inspect
  first : R.ax 4 = launch

def rewriteBy (i : Nat) (args : List Term) (x y : Term) (A : Source)
    (Γ : Sequent) (p : Proof) : Proof :=
  let Δ := SQ.replace Γ .left A x
  .cut Δ (.eqn x y) (.defn Δ i args) (.subst Γ .left A x y p)

def zeroEq : Source := eqn (var 0) (lit 0)
def oneEq : Source := eqn (var 0) (lit 1)
def legalVar : Source := legal 0 (var 0)

/-- At time t the next legal edge clashes with the proposed stop. -/
def clash (n t d : Term) : Proof :=
  let full := addr n t.succ
  let Γ := [lhs (stop n t)]
  rewriteBy 1 [n,t,d] (add (addr n t) d) full legalVar Γ
    (rewriteBy 3 [n,t] (testAt full) (flag n t) oneEq Γ
      (.subst [] .left zeroEq (flag n t) (lit 1)
        (rewriteBy 2 [] (lit 1) (lit 0).succ zeroEq [] (.zero [] (lit 0)))))

def yn (y : Nat) (x : Term) : Source := mem x (.var y)

def into (z y : Nat) (n t : Term) (i : Nat) (args : List Term)
    (src : Term) : Proof :=
  let Zi := yn z t
  let Yi := yn y (addr n t)
  let Γ := [lhs (yn y src), rhs Zi]
  let Z := yn (z+1) (var 0)
  let Y := yn (y+1) (addr n.bump (var 0))
  .negL Γ Y Z.kont (.numberOnly t)
    (.select (rhs Yi :: Γ) [1,0]
      (rewriteBy i args src (addr n t) (yn (y+1) (var 0)) [rhs Yi] (.ident [] Yi)))
    (.negR Γ Zi.up truth
      (.select (SQ.body Γ Zi.up truth) [0,3] (.ident [] Zi.up)))

def leftIntro (z y : Nat) (n : Term) : Source :=
  neg (yn (z+1) (var 0)) (yn (y+1) (addr n.bump (var 0))).kont

def rightIntro (z y : Nat) (n : Term) : Source :=
  neg (yn (y+1) (addr n.bump (var 0))) (yn (z+1) (var 0)).kont

def baseProof : Proof :=
  into 0 3 (var 2) (lit 0) 0 [var 2] (add (lit 0) (var 2))

def baseSeq : Sequent :=
  [lhs (rightIntro 0 3 (var 2)), lhs (yn 3 (add (lit 0) (var 2))),rhs (yn 0 (lit 0))]

variable {R : Arithmetic}

theorem clash_ok (q : Equations R) (n t d : Term) :
    (clash n t d).accepts R [lhs (legal 0 (add (addr n t) d)),lhs (stop n t)] = true := by
  simp only [clash,rewriteBy,Proof.accepts,Proof.check,Bool.and_eq_true,
    decide_eq_true_eq,Proof.conclusion,SQ.equation,Arithmetic.instancePair,q.step,q.look,q.one]
  all_goals repeat' first | rfl | apply decide_eq_true | constructor

set_option maxRecDepth 3000 in
theorem base_ok (q : Equations R) : baseProof.accepts R baseSeq = true := by
  simp only [baseProof,into,rewriteBy,Proof.accepts,Proof.check,Bool.and_eq_true,
    decide_eq_true_eq,Proof.conclusion,SQ.equation,Arithmetic.instancePair,q.start]
  all_goals repeat' first | rfl | constructor

def always (y : Nat) : Source :=
  neg (yn (y+1) (var 0))
    (neg (legal 0 (add (var 1) (var 0))) (yn (y+2) (add (var 1) (var 0))))

/-- From Z(t) obtain a legal successor of [n,t] in Y.
An arbitrary side list is kept through both negative-right rules. -/
def fromZ (z y : Nat) (n t : Term) (Γ : Sequent) (use : Proof) : Proof :=
  let Zi := yn z t
  let Yi := yn y (addr n t)
  let Δ : Sequent := lhs Zi :: lhs (always y) :: Γ
  let Z := yn (z+1) (var 0)
  let Y := yn (y+1) (addr n.bump (var 0))
  let s := add (addr n.bump.bump t.bump.bump) (var 0)
  let Θ := lhs Yi.up :: lhs truth :: Δ.lift
  let Ω := lhs Yi.up :: Γ.lift
  .negL Δ Z Y.kont (.numberOnly t)
    (.select (rhs Zi :: Δ) [1,0] (.ident [] Zi))
    (.negR Δ Yi.up truth
      (.select Θ ([3,0] ++ (List.range Γ.length).map (fun i => i+4))
        (.negL Ω (yn (y+2) (var 0))
            (neg (legal 0 (add (var 1) (var 0))) (yn (y+3) (add (var 1) (var 0))))
            (.numberOnly (addr n.bump t.bump))
          (.select (rhs Yi.up :: Ω) [1,0] (.ident [] Yi.up))
          (.negR Ω (legal 0 s) (yn (y+2) s) use))))

def successor : Proof :=
  let n := var 3
  let i := var 0
  let Γ : Sequent := [lhs (rightIntro 1 4 n),rhs (yn 1 i.succ)]
  let s := add (addr (var 5) (var 2)) (var 0)
  let src := lhs (yn 6 (addr (var 5) (var 2))) :: Γ.lift.lift
  fromZ 1 4 n i Γ
    (.select (lhs (legal 0 s) :: lhs (yn 6 s) :: src) [3,1,4]
      (into 3 6 (var 5) (var 2).succ 1 [var 5,var 2,var 0] s))

def successorSeq : Sequent :=
  [lhs (leftIntro 1 4 (var 3)), lhs (yn 1 (var 0)), lhs (always 4),
    lhs (rightIntro 1 4 (var 3)),rhs (yn 1 (var 0).succ)]

def finish : Proof :=
  let Γ : Sequent := [lhs (stop (var 2) (var 1))]
  let s := add (addr (var 4) (var 3)) (var 0)
  let src := lhs (yn 5 (addr (var 4) (var 3))) :: Γ.lift.lift
  fromZ 0 3 (var 2) (var 1) Γ
    (.select (lhs (legal 0 s) :: lhs (yn 5 s) :: src) [0,3]
      (clash (var 4) (var 3) (var 0)))

def finishSeq : Sequent :=
  [lhs (leftIntro 0 3 (var 2)),lhs (yn 0 (var 1)),lhs (always 3),
    lhs (stop (var 2) (var 1))]

set_option maxRecDepth 3000 in
theorem successor_ok (q : Equations R) : successor.accepts R successorSeq = true := by
  simp only [successor,fromZ,into,rewriteBy,Proof.accepts,Proof.check,Bool.and_eq_true,
    decide_eq_true_eq,Proof.conclusion,SQ.equation,Arithmetic.instancePair,q.step]
  all_goals repeat' first | rfl | apply decide_eq_true | constructor

set_option maxRecDepth 3000 in
theorem finish_ok (q : Equations R) : finish.accepts R finishSeq = true := by
  simp only [finish,fromZ,clash,rewriteBy,Proof.accepts,Proof.check,Bool.and_eq_true,
    decide_eq_true_eq,Proof.conclusion,SQ.equation,Arithmetic.instancePair,q.step,q.look,q.one]
  all_goals repeat' first | rfl | apply decide_eq_true | constructor

end Search
end FiniteCopy
