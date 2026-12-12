import PivotPure

/-! Direct finite reduction of proofs with empty end sequent. Every
instruction takes one step. No test is made of any tree. -/
namespace FiniteCopy
open Graph

namespace Closed

def start (T : Task) (c : Code) : Trace :=
  ⟨⟨⟨clique T.colors (c.grade+1),fun _ => .blank,.root⟩,.run [] [] c⟩,[c.grade+1]⟩

def effect (T : Task) (t : Trace) := t.state.control.execute T t.state.board

def segment (T : Task) (t : Trace) := (effect T t).request.digits T.colors t.label

def reduce (T : Task) (t : Trace) : Trace :=
  let a := effect T t
  ⟨⟨a.out t.state.board,a.control⟩,t.digits ++ segment T t⟩

def atStep (T : Task) (c : Code) : Nat → Trace
  | 0 => start T c
  | n+1 => reduce T (atStep T c n)

structure Valid (T : Task) (t : Trace) : Prop where
  checks : t.state.Checked T
  board : t.state.board.Pure
  control : t.state.control.Pure
  path : (seed (T.colors+1)).Path t.digits t.label
  bound : t.label.Below (seed (T.colors+1))

variable {T : Task} {c : Code} {t : Trace}

theorem initial (p : Proves T.arith [] c) (m : c.maxRow < T.colors) :
    Valid T (start T c) := by
  have early : Env.Before [] (c.grade+1) := fun _ h => (List.not_mem_nil h).elim
  exact ⟨⟨⟨clique_forest _ _,clique_height _ _,History.root_good _ _,fun _ _ => trivial⟩,
      .run (Γ := []) early .nil p m,
      (clique_room _ _).reduce (Nat.le_succ c.grade)⟩,
    fun _ => trivial,by trivial,seed_path _ (Nat.zero_lt_succ _),clique_below_seed _ _⟩

theorem Valid.act (v : Valid T t) : (effect T t).Valid T t.state.board :=
  v.checks.ready.execute_valid v.control.now v.checks.board v.checks.room

theorem Valid.pathStep (v : Valid T t) : t.label.Path (segment T t) (reduce T t).label :=
  v.act.move.path v.checks.board.forest v.checks.board.colors

theorem Valid.drop (v : Valid T t) : (reduce T t).label.Below t.label :=
  v.act.move.below v.checks.board.forest

theorem Valid.next (v : Valid T t) : Valid T (reduce T t) := by
  have clean := v.board.action v.control v.checks.ready
  exact ⟨⟨v.act.table,v.act.entry,v.act.room⟩,clean.1,clean.2,
    v.path.append v.pathStep,v.drop.trans v.bound⟩

theorem valid (p : Proves T.arith [] c) (m : c.maxRow < T.colors) (n : Nat) :
    Valid T (atStep T c n) := by
  induction n with
  | zero => exact initial p m
  | succ _ ih => exact ih.next

end Closed

namespace Proof

def task (R : Arithmetic) (p : Proof) := Task.forCode R 0 (p.compile R)

def stage (R : Arithmetic) (p : Proof) (n : Nat) :=
  Closed.atStep (p.task R) (p.compile R) n

theorem state_closed {R : Arithmetic} {p : Proof} (ok : p.accepts R [] = true) (n : Nat) :
    Closed.Valid (p.task R) (p.stage R n) :=
  Closed.valid (T := p.task R) (p.accepted ok) (Nat.lt_succ_of_le (Nat.le_max_right _ _)) n

/-- This is the finite implication used in the direct consistency argument.
It does not use well-foundedness of the notation system. -/
theorem empty_descent {R : Arithmetic} {p : Proof} (ok : p.accepts R [] = true) (n : Nat) :
    let t := p.stage R n
    let u := p.stage R (n+1)
    let d := Closed.segment (p.task R) t
    (seed p.seedHeight).Path t.digits t.label ∧ t.label.Forest ∧
    d ≠ [] ∧ u.digits = t.digits ++ d ∧ t.label.Path d u.label ∧
    u.label.Below t.label ∧ t.label.Below (seed p.seedHeight) := by
  rw [←colors R 0]
  have v := state_closed ok n
  exact ⟨v.path,v.checks.board.forest,Action.digits_ne _ _ _,rfl,v.pathStep,v.drop,v.bound⟩

end Proof
end FiniteCopy
