import PivotComprehension

/-! A raw, two-sided sequent calculus. Entries carry polarity so that one
list records both sides. Trees include the common side contexts of the
rules. Acceptance uses only comparisons of finite syntax trees. -/
namespace FiniteCopy

inductive Side where
  | left
  | right
  deriving Repr, DecidableEq

structure Signed where
  side : Side
  formula : Source
  deriving Repr, DecidableEq

def lhs (A : Source) : Signed := ⟨.left,A⟩
def rhs (A : Source) : Signed := ⟨.right,A⟩

abbrev Sequent := List Signed

def Signed.up (s : Signed) : Signed := ⟨s.side,s.formula.up⟩

def Sequent.lift (Γ : Sequent) : Sequent := Γ.map Signed.up

def Sequent.pick (Γ : Sequent) (is : List Nat) : Sequent := indexList Γ (lhs .truth) is

def Side.assume : Side → Source → Source
  | .left, A => A
  | .right, A => .kont A

def Signed.slot (s : Signed) : Slot Unit := .plain (s.side.assume s.formula)

def Sequent.slots (Γ : Sequent) : Ctx := Γ.map Signed.slot

theorem Sequent.slots_cons (s : Signed) (Γ : Sequent) :
    slots (s::Γ) = s.slot :: slots Γ := rfl

theorem Sequent.slots_lift (Γ : Sequent) : Γ.lift.slots = raiseCtx Γ.slots := by
  have h : ∀ s : Signed, s.up.slot = s.slot.up := by
    rintro ⟨_|_,A⟩
    · rfl
    exact congrArg Slot.plain (Formula.kont_sub A (Sub.wk Unit)).symm
  simp only [slots, lift, raiseCtx, List.map_map, Function.comp_def, h]

theorem Sequent.slots_pick (Γ : Sequent) (is : List Nat) :
    (Γ.pick is).slots = selectCtx Γ.slots is :=
  (indexList_map Γ (lhs .truth) Signed.slot is).symm

theorem Side.assume_inst (d : Side) (A : Source) (t : Term) :
    d.assume (A.inst (.numberOnly t)) = (d.assume A).inst (.numberOnly t) := by
  cases d
  · rfl
  exact (Formula.kont_sub A _).symm

namespace SQ
open Formula Comprehension

def body (Γ : Sequent) (A B : Source) : Sequent := lhs A :: lhs B :: Γ.lift

def base (Γ : Sequent) (X : SetExp Unit) : Sequent := rhs (.mem (.lit 0) X) :: Γ

def step (Γ : Sequent) (X : SetExp Unit) : Sequent :=
  lhs (.mem (.var 0) X.bump) :: rhs (.mem (.succ (.var 0)) X.bump) :: Γ.lift

def goal (Γ : Sequent) (X : SetExp Unit) (t : Term) : Sequent := lhs (.mem t X) :: Γ

def comp (Γ : Sequent) (D : Source) : Sequent := lhs (forward D) :: lhs (backward D) :: Γ.lift

def replace (Γ : Sequent) (d : Side) (A : Source) (x : Term) : Sequent :=
  Signed.mk d (A.inst (.numberOnly x)) :: Γ

def equation (R : Arithmetic) (i : Nat) (args : List Term) : Source :=
  .eqn (R.instancePair i args).1 (R.instancePair i args).2

theorem body_slots (Γ : Sequent) (A B : Source) :
    (body Γ A B).slots = sources A B Γ.slots := by
  rw [body, Sequent.slots_cons, Sequent.slots_cons, Sequent.slots_lift]; rfl

theorem step_slots (Γ : Sequent) (X : SetExp Unit) :
    (step Γ X).slots = stepCtx X Γ.slots := by
  rw [step, Sequent.slots_cons, Sequent.slots_cons, Sequent.slots_lift]; rfl

theorem comp_slots (Γ : Sequent) (D : Source) :
    (comp Γ D).slots = premise Γ.slots D := body_slots _ _ _

theorem replace_slots (Γ : Sequent) (d : Side) (A : Source) (x : Term) :
    (replace Γ d A x).slots = .plain ((d.assume A).inst (.numberOnly x)) :: Γ.slots := by
  rw [replace, Sequent.slots_cons, Signed.slot, Side.assume_inst]

end SQ

/-- All formulas are ungrounded. Each parameter simultaneously binds a number
and a set. The unused sort is ignored in single-sort quantification. -/
inductive Proof where
  | ident (Γ : Sequent) (A : Source)
  | select (Γ : Sequent) (is : List Nat) (p : Proof)
  | cut (Γ : Sequent) (A : Source) (p q : Proof)
  | negR (Γ : Sequent) (A B : Source) (p : Proof)
  | negL (Γ : Sequent) (A B : Source) (t : PairArg Unit) (p q : Proof)
  | comp (Γ : Sequent) (D : Source) (p : Proof)
  | ind (Γ : Sequent) (X : SetExp Unit) (t : Term) (b s g : Proof)
  | refl (Γ : Sequent) (t : Term)
  | defn (Γ : Sequent) (i : Nat) (args : List Term)
  | zero (Γ : Sequent) (x : Term)
  | inj (Γ : Sequent) (x y : Term)
  | subst (Γ : Sequent) (d : Side) (A : Source) (x y : Term) (p : Proof)
  deriving Repr

namespace Proof
open Formula

def conclusion (R : Arithmetic) : Proof → Sequent
  | .ident Γ A => lhs A :: rhs A :: Γ
  | .select Γ .. | .cut Γ .. | .comp Γ .. | .ind Γ .. => Γ
  | .negR Γ A B _ => rhs (.neg A B) :: Γ
  | .negL Γ A B .. => lhs (.neg A B) :: Γ
  | .refl Γ x => rhs (.eqn x x) :: Γ
  | .defn Γ i args => rhs (SQ.equation R i args) :: Γ
  | .zero Γ x => lhs (.eqn x.succ (.lit 0)) :: Γ
  | .inj Γ x y => lhs (.eqn x.succ y.succ) :: rhs (.eqn x y) :: Γ
  | .subst Γ d A x y _ => lhs (.eqn x y) :: SQ.replace Γ d A x

def check (R : Arithmetic) : Proof → Bool
  | .ident .. | .refl .. | .defn .. | .zero .. | .inj .. => true
  | .select Γ is p => p.check R && decide (p.conclusion R = Γ.pick is)
  | .cut Γ A p q => (p.check R && decide (p.conclusion R = rhs A :: Γ)) &&
      (q.check R && decide (q.conclusion R = lhs A :: Γ))
  | .negR Γ A B p => p.check R && decide (p.conclusion R = SQ.body Γ A B)
  | .negL Γ A B t p q =>
      (p.check R && decide (p.conclusion R = rhs (A.inst t) :: Γ)) &&
      (q.check R && decide (q.conclusion R = rhs (B.inst t) :: Γ))
  | .comp Γ D p => p.check R && decide (p.conclusion R = SQ.comp Γ D)
  | .ind Γ X t b s g =>
      (b.check R && decide (b.conclusion R = SQ.base Γ X)) &&
      (s.check R && decide (s.conclusion R = SQ.step Γ X)) &&
      (g.check R && decide (g.conclusion R = SQ.goal Γ X t))
  | .subst Γ d A _ y p => p.check R && decide (p.conclusion R = SQ.replace Γ d A y)

def accepts (R : Arithmetic) (Γ : Sequent) (p : Proof) : Bool :=
  p.check R && decide (p.conclusion R = Γ)

/-- The maximum of the costs of individual rules. Structural rules and
transport of equations cost no new reference rows. -/
def rows : Proof → Nat
  | .ident .. | .refl .. | .defn .. | .zero .. | .inj .. => 0
  | .select _ _ p | .subst _ _ _ _ _ p => p.rows
  | .cut _ A p q => max (A.rank+2) (max p.rows q.rows)
  | .negR _ A B p => max ((neg A B).rank+1) p.rows
  | .negL _ A B _ p q => max ((neg A B).rank+1) (max p.rows q.rows)
  | .comp _ D p => max (D.rank+3) p.rows
  | .ind _ _ _ b s g => max 2 (max b.rows (max s.rows g.rows))

end Proof
end FiniteCopy
