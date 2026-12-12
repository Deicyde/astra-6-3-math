import PivotExecute

/-! The reduction on finite words, with the emitted list of native digits.
There is no assumption that any of the graphs are well-founded. -/
namespace FiniteCopy
open Graph

def Task.forCode (R : Arithmetic) (e : Nat) (c : Code) : Task :=
  ⟨R,e,max 5 c.maxRow + 1, Nat.lt_succ_of_le (Nat.le_max_left _ _)⟩

def Code.initial (c : Code) := (Control.boot c).grade

theorem Code.initial_pos (c : Code) : 0 < c.initial := Nat.zero_lt_succ _

structure State where
  board : Board
  control : Control

namespace State

def start (T : Task) (c : Code) : State :=
  ⟨⟨clique T.colors c.initial, fun _ => .blank, .root⟩,.boot c⟩

def action (T : Task) (i : Nat) (s : State) : Effect :=
  let m := s.board.receive T.lang i
  (s.control.prepare m.hist).execute T m

def next (T : Task) (i : Nat) (s : State) : State :=
  let a := s.action T i
  ⟨a.out (s.board.receive T.lang i), a.control⟩

def issued (T : Task) (i : Nat) (s : State) : List Nat :=
  (s.action T i).request.digits T.colors s.board.graph

structure Checked (T : Task) (s : State) : Prop where
  board : s.board.Checked T
  ready : Ready T s.board s.control
  room : s.board.graph.Room T.colors s.board.last s.control.grade

variable {T : Task} {s : State} {i : Nat} {c : Code}

theorem start_checked (pr : Proves T.arith (Challenge.context T.testId) c)
    (size : c.maxRow < T.colors) :
    (start T c).Checked T :=
  ⟨⟨clique_forest _ _, clique_height _ _, History.root_good _ _, fun _ _ => trivial⟩,
    .boot pr size, clique_room _ _⟩

theorem next_hist (s : State) (T : Task) (i : Nat) :
    (s.next T i).board.hist = s.board.hist.push T.lang i := rfl

theorem Checked.act (h : s.Checked T) (leg : s.board.hist.Admits T.lang T.testId i) :
    (s.action T i).Valid T (s.board.receive T.lang i) := by
  refine (h.ready.prepare h.board leg).execute_valid (Control.prepared _ _)
    (h.board.receive leg) ?_
  rw [Control.grade_prepare]
  exact h.room

theorem Checked.next (h : s.Checked T) (leg : s.board.hist.Admits T.lang T.testId i) :
    (s.next T i).Checked T :=
  ⟨(h.act leg).table,(h.act leg).entry,(h.act leg).room⟩

theorem Checked.below (h : s.Checked T) (leg : s.board.hist.Admits T.lang T.testId i) :
    (s.next T i).board.graph.Below s.board.graph :=
  (h.act leg).move.below h.board.forest

theorem Checked.path (h : s.Checked T) (leg : s.board.hist.Admits T.lang T.testId i) :
    s.board.graph.Path (s.issued T i) (s.next T i).board.graph :=
  (h.act leg).move.path h.board.forest h.board.colors

theorem issued_ne (s : State) (T : Task) (i : Nat) : s.issued T i ≠ [] :=
  Action.digits_ne _ _ _

end State

structure Trace where
  state : State
  digits : List Nat

namespace Trace

def start (T : Task) (c : Code) : Trace := ⟨.start T c,[c.initial]⟩

def push (T : Task) (a : Trace) (i : Nat) : Trace :=
  ⟨a.state.next T i, a.digits ++ a.state.issued T i⟩

def read (T : Task) (c : Code) (w : List Nat) : Trace := w.foldl (push T) (start T c)

def label (t : Trace) := t.state.board.graph

theorem read_snoc (T : Task) (c : Code) (w : List Nat) (i : Nat) :
    read T c (w ++ [i]) = (read T c w).push T i := by
  rw [read, List.foldl_append]; rfl

structure Certified (T : Task) (w : List Nat) (t : Trace) : Prop where
  history : t.state.board.hist = History.build T.lang w
  checked : t.state.Checked T
  path : (seed (T.colors+1)).Path t.digits t.label
  below : t.label.Below (seed (T.colors+1))

variable {T : Task} {w : List Nat} {i : Nat} {c : Code} {u : Trace}

theorem start_certified (pr : Proves T.arith (Challenge.context T.testId) c)
    (size : c.maxRow < T.colors) : (start T c).Certified T [] :=
  ⟨rfl, State.start_checked pr size,seed_path _ c.initial_pos,clique_below_seed _ _⟩

theorem Certified.push (h : u.Certified T w)
    (leg : (History.build T.lang w).Admits T.lang T.testId i) :
    (u.push T i).Certified T (w++[i]) := by
  rw [←h.history] at leg
  refine ⟨?_,h.checked.next leg, h.path.append (h.checked.path leg),
    (h.checked.below leg).trans h.below⟩
  rw [History.build_snoc, ←h.history]
  rfl

theorem certified (pr : Proves T.arith (Challenge.context T.testId) c)
    (size : c.maxRow < T.colors) (leg : History.Legal T.lang T.testId w) :
    (read T c w).Certified T w := by
  rw [←List.reverse_reverse w] at leg ⊢
  generalize w.reverse = v at leg ⊢
  induction v with
  | nil => exact start_certified pr size
  | cons i v ih =>
    rw [List.reverse_cons] at leg ⊢
    obtain ⟨p,q⟩ := History.legal_snoc.mp leg
    rw [read_snoc]
    exact (ih p).push q

theorem descent (pr : Proves T.arith (Challenge.context T.testId) c)
    (size : c.maxRow < T.colors) (leg : History.Legal T.lang T.testId (w++[i])) :
    let t := read T c w
    let v := read T c (w++[i])
    let d := t.state.issued T i
    d ≠ [] ∧ v.digits = t.digits ++ d ∧ t.label.Path d v.label ∧
      v.label.Below t.label ∧ t.label.Below (seed (T.colors+1)) := by
  obtain ⟨p,q⟩ := History.legal_snoc.mp leg
  have h := certified pr size p
  rw [←h.history] at q
  rw [read_snoc]
  exact ⟨State.issued_ne _ _ _, rfl,h.checked.path q,h.checked.below q,h.below⟩

end Trace

/-- The proof check and input letters alone suffice. The seed has
max(5, largest created reference row)+2 physical rows. -/
theorem finite_reduction {R : Arithmetic} {e : Nat} {c : Code} {w : List Nat} {i : Nat}
    (pr : Proves R (Challenge.context e) c)
    (leg : History.Legal R.lang e (w++[i])) :
    let T := Task.forCode R e c
    let t := Trace.read T c w
    let v := Trace.read T c (w++[i])
    let d := t.state.issued T i
    (seed (T.colors+1)).Path t.digits t.label ∧ t.label.Forest ∧
    d ≠ [] ∧ v.digits = t.digits ++ d ∧ t.label.Path d v.label ∧
    v.label.Below t.label ∧ t.label.Below (seed (T.colors+1)) := by
  let T := Task.forCode R e c
  have bound : c.maxRow < T.colors := Nat.lt_succ_of_le (Nat.le_max_right _ _)
  have h := Trace.certified (T := T) pr bound (History.legal_snoc.mp leg).1
  exact ⟨h.path,h.checked.board.forest,Trace.descent (T := T) pr bound leg⟩

end FiniteCopy
