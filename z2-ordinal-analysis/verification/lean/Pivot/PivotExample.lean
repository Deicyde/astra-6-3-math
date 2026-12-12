import PivotOrdinary

/-! End-to-end check on a literal proof. The least zero of the
numerical test b(n,t) is n. A redundant high cut may be put over the
proof. The search proof is transformed and checked again. -/
namespace FiniteCopy.Example
open Formula Term

def test (n t : Nat) := if n = t then 0 else 1
def language : Language := ⟨fun _ _ => 0,fun _ _ => 0,fun _ => test⟩
def axioms : Nat → Term × Term := fun _ => (.app 5 (.var 0) (.var 0),.lit 0)
def R : Arithmetic := ⟨language,axioms,by
  intro i v
  change test (v 0) (v 0) = 0
  simp [test]⟩

theorem primitive : R.lang.Primitive := by
  apply Language.primitives language Built.zero Built.zero
  exact (Built.index.eq Built.prev).branch Built.zero (Built.const 1)

theorem binary : Binary (R.lang.aux 0) := by
  change ∀ n t, test n t = 0 ∨ test n t = 1
  intro n t
  unfold test
  split <;> simp

def stop : Source := eqn (app 5 (var 1) (var 0)) (lit 0)
def derivation : Proof :=
  .negR [] (neg stop truth) truth
    (.negL [lhs truth] stop truth (.numberOnly (var 0))
      (.defn [lhs truth] 0 [var 0]) (.refl [lhs truth] (lit 0)))

theorem checked : derivation.accepts R [rhs (asksZero 0)] = true := by decide

def extra : Nat → Source
  | 0 => truth
  | n+1 => (extra n).kont

def redundant (n : Nat) :=
  let Γ := [rhs (asksZero 0)]
  Proof.cut Γ (extra n) (.select (rhs (extra n)::Γ) [1] derivation)
    (.select (lhs (extra n)::Γ) [1] derivation)

theorem still_checked (n : Nat) : (redundant n).accepts R [rhs (asksZero 0)] = true := by
  have q : derivation.check R = true := (Proof.parts checked).1
  simp only [redundant,Proof.accepts,Proof.check,q,Bool.and_eq_true,decide_eq_true_eq]
  repeat' first | rfl | apply decide_eq_true | constructor

def wrapped (n : Nat) := (Expand.tree 0 (redundant n)).toSearch

def compiled (n : Nat) := (wrapped n).compress (Expand.system R 0) (question 0)

theorem compiled_ok (n : Nat) :
    (compiled n).accepts (Expand.system R 0) (question 0) = true ∧ (compiled n).cutRank = 0 :=
  let pr := Proof.compress_word (Proof.toSearch_ok (Expand.equations R 0)
    (Proof.extended (still_checked n)))
  ⟨pr.1,pr.2.1⟩

def report (n : Nat) : Nat × Nat × Nat × Nat × Nat × Bool :=
  let b := wrapped n
  let c := compiled n
  (b.cutRank,b.seedHeight,c.cutRank,c.seedHeight,c.instances.length,
    c.accepts (Expand.system R 0) (question 0))

#eval report 17

end FiniteCopy.Example
