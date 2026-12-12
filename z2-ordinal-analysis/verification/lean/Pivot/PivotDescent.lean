import PivotCompiler
import PivotTrace

/-! From the raw Boolean checker for sequent proofs to the graph order.
Labels and reduction digits are defined on all finite input strings. -/
namespace FiniteCopy
open Graph

def question (e : Nat) : Sequent := [rhs (Challenge.word e)]

namespace Proof

def seedHeight (p : Proof) := max 5 p.rows + 2

def read (R : Arithmetic) (e : Nat) (p : Proof) (w : List Nat) :=
  let c := p.compile R
  Trace.read (.forCode R e c) c w

def label (R : Arithmetic) (e : Nat) (p : Proof) (w : List Nat) := (p.read R e w).label

def issued (R : Arithmetic) (e : Nat) (p : Proof) (w : List Nat) (i : Nat) :=
  (p.read R e w).state.issued (.forCode R e (p.compile R)) i

theorem colors (R : Arithmetic) (e : Nat) (p : Proof) :
    (Task.forCode R e (p.compile R)).colors+1 = p.seedHeight := by
  change max 5 (p.compile R).maxRow+2 = max 5 p.rows+2
  rw [compile_rows]

variable {R : Arithmetic} {p : Proof} {w : List Nat} {e i : Nat}

theorem label_ok (ok : p.accepts R (question e) = true)
    (leg : History.Legal R.lang e w) :
    (seed p.seedHeight).Path (p.read R e w).digits (p.label R e w) ∧
    (p.label R e w).Forest ∧ (p.label R e w).Below (seed p.seedHeight) := by
  rw [←colors R e]
  have h := Trace.certified (T := Task.forCode R e (p.compile R)) (w := w)
    (accepted ok) (Nat.lt_succ_of_le (Nat.le_max_right _ _)) leg
  exact ⟨h.path,h.checked.board.forest,h.below⟩

/-- No interpreter, proof of future realizability, or run certificate
is supplied as a hypothesis. The finite proof checker and the tests on
the traversed edges are the only input conditions. -/
theorem descent (ok : p.accepts R (question e) = true)
    (leg : History.Legal R.lang e (w++[i])) :
    let d := p.issued R e w i
    (seed p.seedHeight).Path (p.read R e w).digits (p.label R e w) ∧
    (p.label R e w).Forest ∧
    d ≠ [] ∧ (p.read R e (w++[i])).digits = (p.read R e w).digits ++ d ∧
    (p.label R e w).Path d (p.label R e (w++[i])) ∧
    (p.label R e (w++[i])).Below (p.label R e w) ∧
    (p.label R e w).Below (seed p.seedHeight) := by
  rw [←colors R e]
  exact finite_reduction (R := R) (c := p.compile R) (accepted ok) leg

theorem decrease (ok : p.accepts R (question e) = true)
    (leg : History.Legal R.lang e (w++[i])) :
    (p.label R e (w++[i])).Below (p.label R e w) :=
  (descent ok leg).2.2.2.2.2.1

/-- The single empty selection is right weakening from the empty conclusion. -/
def weaken (e : Nat) (p : Proof) := Proof.select (question e) [] p

theorem weaken_ok (ok : p.accepts R [] = true) (e : Nat) :
    (p.weaken e).accepts R (question e) = true := by
  change (p.accepts R [] && decide (question e = question e)) = true
  simp [ok]

theorem weaken_height (e : Nat) (p : Proof) : (p.weaken e).seedHeight = p.seedHeight := rfl

end Proof

/-- Strict order restricted to finite labels in the cone of a specified seed. -/
def InCone (h : Nat) (G : Graph) :=
  G.Forest ∧ G.Below (seed h) ∧ ∃ d, (seed h).Path d G

def ConeLt (h : Nat) (G F : Graph) := InCone h G ∧ InCone h F ∧ G.Below F

def SectionWF (h : Nat) := WellFounded (ConeLt h)

def prefixes (a : Nat → Nat) : Nat → List Nat
  | 0 => []
  | n+1 => prefixes a n ++ [a n]

def Branch (L : Language) (e : Nat) (a : Nat → Nat) :=
  ∀ n, History.Legal L e (prefixes a n)

variable {R : Arithmetic} {p : Proof} {e : Nat} {a : Nat → Nat}

theorem Proof.in_cone (ok : p.accepts R (question e) = true)
    {w : List Nat} (leg : History.Legal R.lang e w) :
    InCone p.seedHeight (p.label R e w) :=
  let h := Proof.label_ok ok leg
  ⟨h.2.1,h.2.2,_,h.1⟩

theorem Proof.on_branch (ok : p.accepts R (question e) = true)
    (branch : Branch R.lang e a) (n : Nat) :
    ConeLt p.seedHeight (p.label R e (prefixes a (n+1))) (p.label R e (prefixes a n)) :=
  ⟨in_cone ok (branch _),in_cone ok (branch _),decrease ok (branch (n+1))⟩

theorem no_descent {α : Type} {r : α → α → Prop} (wf : WellFounded r) (f : Nat → α)
    (down : ∀ n, r (f (n+1)) (f n)) : False := by
  have h : ∀ x, ∀ n, f n = x → False := by
    intro x
    induction x using wf.induction with
    | h x ih =>
      intro n e
      apply ih (f (n+1)) _ (n+1) rfl
      rw [←e]
      exact down n
  exact h _ 0 rfl

theorem Proof.excludes (ok : p.accepts R (question e) = true)
    (wf : SectionWF p.seedHeight) (a : Nat → Nat) : ¬ Branch R.lang e a :=
  fun branch => no_descent wf (fun n => p.label R e (prefixes a n)) (on_branch ok branch)

/-- Conditional consistency, using only the section calculated for the
particular proof and any tree with a known infinite branch. -/
theorem proof_consistency (wf : SectionWF p.seedHeight) (branch : Branch R.lang e a) :
    p.accepts R [] ≠ true :=
  fun ok => Proof.excludes (Proof.weaken_ok ok e) wf a branch

end FiniteCopy
