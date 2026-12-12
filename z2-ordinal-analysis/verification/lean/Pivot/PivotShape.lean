import PivotOccurs
import PivotReadback

/-! Visibility of both sorts of bound variable under substitution.
The second sort uses the occurrence test in PivotOccurs. -/
namespace FiniteCopy

def Term.mentions : Term → Nat → Bool
  | .lit _, _ => false
  | .var n, j => decide (n = j)
  | .app _ x y, j => x.mentions j || y.mentions j

theorem Term.bump_zero (x : Term) : x.bump.mentions 0 = false := by
  induction x with
  | lit => rfl
  | var i => simp [bump,sub,mentions]
  | app a x y hx hy =>
    change (x.bump.mentions 0 || y.bump.mentions 0) = false
    rw [hx,hy];rfl

theorem Term.bump_succ (x : Term) (j : Nat) :
    x.bump.mentions (j+1) = x.mentions j := by
  induction x with
  | lit => rfl
  | var i => simp [bump,sub,mentions]
  | app a x y hx hy =>
    change (x.bump.mentions (j+1) || y.bump.mentions (j+1)) = _
    rw [hx,hy,mentions]

def KeepsNumber (s : Ren) (j : Nat) :=
  ∀ i, (s.num i).mentions j = decide (i = j)

theorem KeepsNumber.zero (s : Ren) : KeepsNumber s.lift 0 := by
  rintro (_|i)
  · rfl
  change (s.num i).bump.mentions 0 = _
  rw [Term.bump_zero];simp

theorem KeepsNumber.raise {s : Ren} {j : Nat} (h : KeepsNumber s j) :
    KeepsNumber s.lift (j+1) := by
  rintro (_|i)
  · simp [Sub.lift,Term.mentions]
  change (s.num i).bump.mentions (j+1) = _
  rw [Term.bump_succ,h];simp

theorem Term.mentions_sub (x : Term) {s : Ren} {j : Nat} (h : KeepsNumber s j) :
    (x.sub s.num).mentions j = x.mentions j := by
  induction x with
  | lit => rfl
  | var i => exact h i
  | app a x y hx hy => rw [sub,mentions,mentions,hx,hy]

namespace Formula

def mentions : Source → Nat → Bool
  | eqn x y, j => x.mentions j || y.mentions j
  | mem x _, j => x.mentions j
  | neg A B, j => A.mentions (j+1) || B.mentions (j+1)

theorem mentions_sub (A : Source) {s : Ren} {j : Nat} (h : KeepsNumber s j) :
    (A.sub s).mentions j = A.mentions j := by
  induction A generalizing s j with
  | eqn x y => rw [sub,mentions,mentions,x.mentions_sub h,y.mentions_sub h]
  | mem x Y => exact x.mentions_sub h
  | neg A B ha hb => rw [sub,mentions,mentions,ha h.raise,hb h.raise]

/-- The whole tree of quantifier activities survives, including
numerical components, vacuous binders and both operands. -/
inductive Shape where
  | eq
  | incidence
  | branch (number row : Bool) (a b : Shape)
  deriving DecidableEq, Repr

def shape : Source → Shape
  | eqn .. => .eq
  | mem .. => .incidence
  | neg A B => .branch (A.mentions 0 || B.mentions 0) (binds A B) A.shape B.shape

theorem shape_sub (A : Source) (s : Ren) : (A.sub s).shape = A.shape := by
  induction A generalizing s with
  | eqn | mem => rfl
  | neg A B ha hb =>
    rw [sub,shape,shape,binds,binds,mentions_sub _ (KeepsNumber.zero s),
      mentions_sub _ (KeepsNumber.zero s),uses_sub _ (Retains.zero s),
      uses_sub _ (Retains.zero s),ha,hb]

end Formula
end FiniteCopy
