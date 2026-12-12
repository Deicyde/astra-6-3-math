import PivotStore

/-! The batch for number induction. Index i stores the continuation for
membership at t−i. All the closures occupy the same row regardless of t. -/
namespace FiniteCopy
open Formula

structure Batch where
  saved : Ctx
  set : SetExp Unit
  target : Term
  base : Code
  step : Code
  goal : Code
  env : Env
  args : Refs

namespace Batch
open Board

def tails (B : Batch) : Ctx :=
  .plain (kont (.mem (.succ (.var 0)) B.set.bump)) :: raiseCtx B.saved

def count (B : Batch) (T : Task) := B.target.ground T.lang B.env

def free (B : Batch) := max B.base.grade (max B.step.grade B.goal.grade)

def atIndex (B : Batch) (T : Task) (M : Board) : Nat → Body
  | 0 => .unary B.saved (.mem B.target B.set) B.env B.args B.goal
  | i+1 => .unary B.tails (.mem (.var 0) B.set.bump) (.atNum (B.count T - (i+1)) :: B.env)
      (M.point T.colors i :: B.args) B.step

def write (B : Batch) (T : Task) (M : Board) (i : Nat) := Cell.closure (B.atIndex T M i)

def out (B : Batch) (T : Task) (M : Board) :=
  M.alloc T.colors (B.count T + 1) (B.write T M)

def type (B : Batch) (n : Nat) : Ground := kont (.mem (.lit n) (.const (B.set.ground B.env)))

def effect (B : Batch) (T : Task) (M : Board) :=
  Effect.allocate T M (B.count T + 1) (B.write T M)
    (.run B.env (M.point T.colors (B.count T) :: B.args) B.base)

theorem at_type (B : Batch) (T : Task) (M : Board) (i : Nat) :
    (B.atIndex T M i).type T = B.type (B.count T - i) := by
  cases i with
  | zero =>
    rw [atIndex, Body.type, gr_mem]
    rfl
  | succ i =>
    rw [atIndex, Body.type, gr_mem, SetExp.ground_bump]
    rfl

theorem at_rank (B : Batch) (T : Task) (M : Board) (i : Nat) :
    ((B.atIndex T M i).type T).rank+1 = 2 := by rw [at_type]; rfl

theorem at_grade (B : Batch) (T : Task) (M : Board) (i : Nat) :
    (B.atIndex T M i).grade ≤ B.free := by
  cases i <;> simp only [atIndex, Body.grade, free] <;> omega

structure Checks (T : Task) (M : Board) (B : Batch) : Prop where
  ok : M.Checked T
  room : M.graph.Room T.colors M.last (B.free+1)
  earlier : B.env.Before M.last
  vals : Values T M M.last B.env B.saved B.args
  base : Proves T.arith (baseCtx B.set B.saved) B.base
  step : Proves T.arith (stepCtx B.set B.saved) B.step
  goal : Proves T.arith (targetCtx B.set B.target B.saved) B.goal
  sBase : B.base.maxRow < T.colors
  sStep : B.step.maxRow < T.colors
  sGoal : B.goal.maxRow < T.colors

variable {B : Batch} {T : Task} {M : Board} {i : Nat}

theorem Checks.access (h : B.Checks T M) (le : i ≤ B.count T + 1) :
    Access M (B.out T M) M.last (M.point T.colors i) T.colors id :=
  alloc_access h.ok h.room le (B.write T M)

/-- This proof reads the previous cell's header, never its execution. -/
theorem Checks.link (h : B.Checks T M) (l : i ≤ B.count T) :
    Available T (B.out T M) (M.point T.colors (i+1)) (.plain (B.type (B.count T-i)))
      (M.point T.colors i) := by
  have atCell : (B.out T M).cells (M.point T.colors i) = .closure (B.atIndex T M i) :=
    alloc_hit h.ok h.room (Nat.lt_succ_of_le l) (B.write T M)
  have cap : ((B.atIndex T M i).type T).rank+1 < T.colors := by
    rw [at_rank]; exact Nat.lt_trans (by decide : 2 < 5) T.space
  rw [← B.at_type T M]
  exact .of_body atCell cap (alloc_edge h.ok h.room cap (Nat.lt_succ_self i)
    (Nat.succ_le_succ l) (B.write T M))

theorem Checks.record (h : B.Checks T M) (lt : i < B.count T + 1) :
    (B.write T M i).Checked T (B.out T M) (M.point T.colors i) := by
  have keep := h.access (Nat.le_of_lt lt)
  have vals := h.vals.keep keep
  have early := h.earlier.later keep.endpoint
  refine ⟨?_, by rw [at_rank]; exact Nat.lt_trans (by decide : 2 < 5) T.space,
    (alloc_room h.ok h.room (Nat.le_of_lt lt) (B.write T M)).reduce (B.at_grade T M i)⟩
  cases i with
  | zero => exact ⟨early, vals, h.goal, h.sGoal⟩
  | succ i =>
    let p := Param.atNum (B.count T - (i+1))
    refine ⟨early.push (p := p) (by trivial), .cons ?_ (vals.raise p), h.step, h.sStep⟩
    rw [Slot.gr, gr_kont, gr_mem, SetExp.ground_bump, Term.ground_succ]
    have eq : (Term.var 0).ground T.lang (p::B.env) + 1 = B.count T - i := by
      change (B.count T - (i+1))+1 = _
      omega
    rw [eq]
    exact h.link (by omega)

theorem Checks.valid (h : B.Checks T M) : (B.effect T M).Valid T M := by
  have keep := h.access (Nat.le_refl _)
  refine Effect.allocate_valid h.ok h.room (fun _ => h.record) ?_ (Nat.le_max_left _ _)
  refine .run (h.earlier.later keep.endpoint) (.cons ?_ (h.vals.keep keep)) h.base h.sBase
  rw [Slot.gr, gr_kont, gr_mem]
  have edge := h.link (Nat.le_refl _)
  rw [Nat.sub_self] at edge
  exact edge

end Batch
end FiniteCopy
