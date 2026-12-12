import Init

/-!
The path order on the shapes of cumulative sequent proofs.
The direction of the relation is from the smaller tree to the larger.
No logical or soundness assumption is used in this file.
-/
namespace FiniteCopy.CutOrder

inductive Tree where
  | stop
  | join (index : Nat) (left right : Tree)
  deriving DecidableEq, Repr

open Tree

def nodes : Tree → Nat
  | stop => 1
  | join _ a b => nodes a + nodes b + 1

/-- Lexicographic path order with a constant and binary symbols. -/
inductive Below : Tree → Tree → Prop where
  | stop {i a b} : Below .stop (join i a b)
  | left {i a b} : Below a (join i a b)
  | right {i a b} : Below b (join i a b)
  | underLeft {i a b t} : Below t a → Below t (join i a b)
  | underRight {i a b t} : Below t b → Below t (join i a b)
  | lower {i j a b c d} : j < i → Below c (join i a b) → Below d (join i a b) →
      Below (join j c d) (join i a b)
  | first {i a b c d} : Below c a → Below d (join i a b) → Below (join i c d) (join i a b)
  | second {i a b d} : Below d b → Below (join i a d) (join i a b)

variable {i j : Nat} {a b c d x y z : Tree}

theorem Below.leftMono (p : Below c a) (i b) : Below (join i c b) (join i a b) :=
  .first p .right

theorem Below.rightMono (p : Below d b) (i a) : Below (join i a d) (join i a b) :=
  .second p

theorem accStop : Acc Below stop := .intro _ (by intro t l; cases l)

theorem accJoin (i : Nat) (ac : Acc Below a) (bc : Acc Below b) : Acc Below (join i a b) := by
  induction i using Nat.strongRecOn generalizing a b with
  | ind i lt =>
    induction ac generalizing b with
    | intro a la ia =>
      induction bc with
      | intro b lb ib =>
        refine .intro _ ?_
        intro v
        induction v with
        | stop => exact fun _ => accStop
        | join j c d ic id =>
          intro h
          cases h with
          | left => exact .intro _ la
          | right => exact .intro _ lb
          | underLeft e => exact la _ e
          | underRight e => exact lb _ e
          | lower l l₁ l₂ => exact lt _ l (ic l₁) (id l₂)
          | first l r => exact ia _ l (id r)
          | second l => exact ib _ l

theorem wf : WellFounded Below := by
  constructor
  intro t
  induction t with
  | stop => exact accStop
  | join i _ _ l r => exact accJoin i l r

theorem Below.irrefl (x : Tree) : ¬Below x x := by
  induction x using wf.induction with
  | h x ih => exact fun e => ih _ e e

theorem Below.fst (p : Below (join i a b) x) : Below a x := by
  induction x with
  | stop => cases p
  | join j c d l r =>
    cases p with
    | left => exact .underLeft .left
    | right => exact .underRight .left
    | underLeft e => exact .underLeft (l e)
    | underRight e => exact .underRight (r e)
    | lower _ q _ => exact q
    | first e _ => exact .underLeft e
    | second _ => exact .left

theorem Below.snd (p : Below (join i a b) x) : Below b x := by
  induction x with
  | stop => cases p
  | join j c d l r =>
    cases p with
    | left => exact .underLeft .right
    | right => exact .underRight .right
    | underLeft e => exact .underLeft (l e)
    | underRight e => exact .underRight (r e)
    | lower _ _ q => exact q
    | first _ e => exact e
    | second e => exact .underRight e

end FiniteCopy.CutOrder
