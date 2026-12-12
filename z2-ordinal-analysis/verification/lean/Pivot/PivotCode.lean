import PivotSlots

/-! A first-order negative calculus. The subject is a finite command tree
with ordinary variable and occurrence indices. There are no labels,
certificates of execution or functions of future answers in the syntax. -/
namespace FiniteCopy

open Formula Slot

/-- The proof language is fixed before any proof. Numerical equations are
defining equations of its fixed signature, with the displayed soundness
check on the intended natural numbers. -/
structure Arithmetic where
  lang : Language
  ax : Nat → Term × Term
  law : ∀ i v, (ax i).1.eval lang v = (ax i).2.eval lang v

def Arithmetic.instancePair (R : Arithmetic) (i : Nat) (args : List Term) : Term × Term :=
  let s := fun j => args[j]?.getD (.lit 0)
  ((R.ax i).1.sub s, (R.ax i).2.sub s)

theorem Term.eval_sub (L : Language) (s : Nat → Term) (v : Nat → Nat) (t : Term) :
    (t.sub s).eval L v = t.eval L (fun i => (s i).eval L v) := by
  induction t with
  | lit | var => rfl
  | app k x y ih jh => rw [sub, eval, ih, jh, eval]

theorem Arithmetic.instance_holds (R : Arithmetic) (i : Nat) (args : List Term) (E : Env) :
    (R.instancePair i args).1.ground R.lang E = (R.instancePair i args).2.ground R.lang E := by
  unfold instancePair Term.ground
  dsimp only
  rw [Term.eval_sub, Term.eval_sub, R.law]

def indexList {α : Type} (xs : List α) (fallback : α) (is : List Nat) : List α :=
  is.map (fun i => xs[i]?.getD fallback)

def selectCtx (Γ : Ctx) (is : List Nat) : Ctx :=
  indexList Γ (.plain .truth) is

def sources (A B : Source) (Γ : Ctx) : Ctx := .plain A :: .plain B :: raiseCtx Γ

def stepCtx (X : SetExp Unit) (Γ : Ctx) : Ctx :=
  .plain (.mem (.var 0) X.bump) ::
  .plain (kont (.mem (.succ (.var 0)) X.bump)) :: raiseCtx Γ

def baseCtx (X : SetExp Unit) (Γ : Ctx) : Ctx :=
  .plain (kont (.mem (.lit 0) X)) :: Γ

def targetCtx (X : SetExp Unit) (t : Term) (Γ : Ctx) : Ctx :=
  .plain (.mem t X) :: Γ

/-- The first three input slots of a call are its procedure and two arguments.
A selection can permute, discard or repeat positions. An out-of-range
selection inserts the harmless literal 0=0. All context annotations are
finite lists of ungrounded types. -/
inductive Code where
  | call (parameter : PairArg Unit)
  | select (indices : List Nat) (after : Code)
  | make (saved : Ctx) (A B : Source) (body after : Code)
  | declare (D : Source) (after : Code)
  | pack (number : Term) (after : Code)
  | unpack (number : Term)
  | induct (saved : Ctx) (X : SetExp Unit) (target : Term) (base step goal : Code)
  | refl (t : Term) (after : Code)
  | eqAx (i : Nat) (args : List Term) (after : Code)
  | pred (after : Code)
  | cast (A : Source) (after : Code)
  | impossible
  deriving Repr

namespace Code

def grade : Code → Nat
  | .call _ | .unpack _ | .impossible => 0
  | .select _ c | .declare _ c | .pack _ c | .refl _ c | .eqAx _ _ c
  | .pred c | .cast _ c => c.grade + 1
  | .make _ _ _ b c => max b.grade c.grade + 1
  | .induct _ _ _ b s g => max b.grade (max s.grade g.grade) + 1

/-- Largest row of a reference created by the program. -/
def maxRow : Code → Nat
  | .call _ | .unpack _ | .impossible => 0
  | .select _ c | .refl _ c | .eqAx _ _ c | .pred c | .cast _ c => c.maxRow
  | .pack _ c => max 1 c.maxRow
  | .declare D c => max (D.rank+3) c.maxRow
  | .make _ A B b c => max ((Formula.neg A B).rank+1) (max b.maxRow c.maxRow)
  | .induct _ _ _ b s g => max 2 (max b.maxRow (max s.maxRow g.maxRow))

end Code

/-- Predicate on proof trees. No computation premise refers to the graph. -/
inductive Proves (R : Arithmetic) : Ctx → Code → Prop
  | call {Γ A B} (p : PairArg Unit) :
      Proves R (.plain (.neg A B) :: .plain (A.inst p) :: .plain (B.inst p) :: Γ) (.call p)
  | select {Γ c} (is : List Nat) :
      Proves R (selectCtx Γ is) c → Proves R Γ (.select is c)
  | make {Γ A B c d} :
      Proves R (sources A B Γ) c → Proves R (.plain (.neg A B) :: Γ) d →
      Proves R Γ (.make Γ A B c d)
  | declare {Γ D c} :
      Proves R (newMarker D :: raiseCtx Γ) c → Proves R Γ (.declare D c)
  | pack {Γ X D t c} :
      Proves R (.plain (.mem t X) :: .marker X D ::
        .plain (D.inst (.numberOnly t)) :: Γ) c →
      Proves R (.marker X D :: .plain (D.inst (.numberOnly t)) :: Γ) (.pack t c)
  | unpack {Γ X D} (t : Term) :
      Proves R (.marker X D :: .plain (.mem t X) ::
        .plain (kont (D.inst (.numberOnly t))) :: Γ) (.unpack t)
  | induct {Γ X t b s g} :
      Proves R (baseCtx X Γ) b → Proves R (stepCtx X Γ) s → Proves R (targetCtx X t Γ) g →
      Proves R Γ (.induct Γ X t b s g)
  | refl {Γ t c} : Proves R (.plain (.eqn t t) :: Γ) c → Proves R Γ (.refl t c)
  | eqAx {Γ i args c} : Proves R (.plain (.eqn (R.instancePair i args).1
      (R.instancePair i args).2) :: Γ) c → Proves R Γ (.eqAx i args c)
  | pred {Γ x y c} : Proves R (.plain (.eqn x y) :: Γ) c →
      Proves R (.plain (.eqn x.succ y.succ) :: Γ) (.pred c)
  | cast {Γ x y A c} : Proves R (.plain (A.inst (.numberOnly y)) :: Γ) c →
      Proves R (.plain (.eqn x y) :: .plain (A.inst (.numberOnly x)) :: Γ) (.cast A c)
  | impossible {Γ} (t : Term) :
      Proves R (.plain (.eqn t.succ (.lit 0)) :: Γ) .impossible

end FiniteCopy
