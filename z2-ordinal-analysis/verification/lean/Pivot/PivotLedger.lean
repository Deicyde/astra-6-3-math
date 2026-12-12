import PivotChallenge
import PivotAction

/-! First-order stored data and their local reference tests. A slot reads
only its own indexed target. The target's fields are checked separately. -/
namespace FiniteCopy

structure Task where
  arith : Arithmetic
  testId : Nat
  colors : Nat
  space : 5 < colors

def Task.lang (T : Task) := T.arith.lang

abbrev Refs := List Nat

/-- A closure is a finite tagged packet of syntax, a valuation and field positions. -/
inductive Body where
  | bind (Γ : Ctx) (A B : Source) (E : Env) (xs : Refs) (c : Code)
  | unary (Γ : Ctx) (A : Source) (E : Env) (xs : Refs) (c : Code)
  | root
  | oracle
  deriving Repr

namespace Body
open Formula

def type (T : Task) : Body → Ground
  | .bind _ A B E _ _ => (neg A B).gr T.lang E
  | .unary _ A E _ _ => kont (A.gr T.lang E)
  | .root => kont (Challenge.word T.testId)
  | .oracle => Challenge.oracle T.testId

def grade : Body → Nat
  | .bind _ _ _ _ _ c | .unary _ _ _ _ c => c.grade
  | .root => 1
  | .oracle => 0

def move (f : Nat → Nat) : Body → Body
  | .bind Γ A B E xs c => .bind Γ A B (E.move f) (xs.map f) c
  | .unary Γ A E xs c => .unary Γ A (E.move f) (xs.map f) c
  | .root => .root
  | .oracle => .oracle

theorem type_move (T : Task) (d : Body) (f : Nat → Nat) :
    (d.move f).type T = (d.type T).move f := by
  cases d with
  | bind => exact Formula.gr_move _ _ _ _
  | unary => rw [move, type, type, Formula.gr_move, Formula.kont_move]
  | root => simp only [move, type, Formula.kont_move, Challenge.word_move]
  | oracle => exact (Challenge.oracle_move _ _).symm

theorem grade_move (d : Body) (f : Nat → Nat) : (d.move f).grade = d.grade := by
  cases d <;> rfl

theorem neg_type (T : Task) (d : Body) : ∃ A B, d.type T = neg A B := by
  cases d with
  | bind Γ A B E xs c => exact ⟨_,_,gr_neg _ _ _ _⟩
  | unary Γ A E xs c => exact ⟨(A.gr T.lang E).up, truth, rfl⟩
  | root => exact ⟨(Challenge.word T.testId).up, truth, rfl⟩
  | oracle => exact ⟨Challenge.hLeft, Challenge.hRight T.testId, rfl⟩

end Body

inductive Cell where
  | blank
  | mark (D : Source) (E : Env)
  | token (m n field : Nat)
  | closure (d : Body)
  deriving Repr

def Cell.move (f : Nat → Nat) : Cell → Cell
  | .blank => .blank
  | .mark D E => .mark D (E.move f)
  | .token m n x => .token (f m) n (f x)
  | .closure d => .closure (d.move f)

theorem Name.move_id (n : Name) : n.move id = n := by cases n <;> rfl

theorem Param.move_id (n : Param) : n.move id = n := by
  rw [move, Name.move_id]

theorem Env.move_id (E : Env) : E.move id = E := by
  unfold move
  rw [show Param.move id = id from funext Param.move_id, List.map_id]

theorem Body.move_id (d : Body) : d.move id = d := by
  cases d <;> simp only [move, Env.move_id, List.map_id]

theorem Cell.move_id (d : Cell) : d.move id = d := by
  cases d <;> simp only [move, Env.move_id, Body.move_id, id_eq]

theorem Formula.move_id (A : Ground) : A.move id = A := by
  unfold move formMove
  rw [show Name.move id = id from funext Name.move_id, sub_id]

theorem Slot.move_id (s : Slot Name) : s.move id = s := by
  cases s with
  | plain => rw [move, Formula.move_id]
  | marker x D =>
    rw [move, Formula.move_id]
    cases x with
    | var => rfl
    | const a => exact congrArg (fun v => Slot.marker (.const v) D) (Name.move_id a)

/-- Only positions strictly below the last vertex are occupied. -/
structure Board where
  graph : Graph
  cells : Nat → Cell
  hist : History

def Board.last (M : Board) := M.graph.last

/-- The two logical constants and all three reference kinds. The graph
marks are required at their own endpoints, not at every later one. -/
inductive Available (T : Task) (M : Board) (y : Nat) : Slot Name → Nat → Prop where
  | eqn (n : Nat) {x : Nat} (le : x ≤ y) :
      Available T M y (.plain (.eqn (.lit n) (.lit n))) x
  | external {n x : Nat} (le : x ≤ y) (e : M.hist.Known n) :
      Available T M y (.plain (.mem (.lit n) (.const .ext))) x
  | token {m n x z} (hit : M.cells x = .token m n z) (edge : M.graph.Edge 1 x y) :
      Available T M y (.plain (.mem (.lit n) (.const (.decl m)))) x
  | closure {A B x d} (hit : M.cells x = .closure d)
      (ty : d.type T = .neg A B) (cap : (Formula.neg A B).rank+1 < T.colors)
      (edge : M.graph.Edge ((Formula.neg A B).rank+1) x y) :
      Available T M y (.plain (.neg A B)) x
  | marker {m D E} (hit : M.cells m = .mark D E) (cap : D.rank+3 < T.colors)
      (edge : M.graph.Edge (D.rank+3) m y) :
      Available T M y (.marker (.const (.decl m)) (D.family T.lang E)) m

variable {T : Task} {M : Board} {y x m n : Nat} {s : Slot Name} {d : Body}
  {D : Source} {E : Env} {Γ : Ctx} {xs : Refs}

theorem Available.row_lt (a : Available T M y s x) : s.row < T.colors := by
  have sp := T.space
  cases a with
  | eqn | external | token => exact Nat.lt_trans (by decide : 1 < 5) sp
  | closure h e bound edge => exact bound
  | marker h bound edge => rw [Slot.row, Formula.family_rank]; exact bound

theorem Available.le (a : Available T M y s x) : x ≤ y := by
  cases a with
  | eqn _ b | external b _ => exact b
  | token _ t | marker _ _ t | closure _ _ _ t => exact Nat.le_of_lt t.lt

theorem Available.of_body (hit : M.cells x = .closure d) (cap : (d.type T).rank+1 < T.colors)
    (edge : M.graph.Edge ((d.type T).rank+1) x y) :
    Available T M y (.plain (d.type T)) x := by
  obtain ⟨A,B,h⟩ := Body.neg_type T d
  rw [h] at cap edge ⊢
  exact .closure hit h cap edge

theorem Available.eqn_true (a : Available T M y (.plain (.eqn (.lit n) (.lit m))) x) : n = m := by
  cases a; rfl

theorem Available.known (a : Available T M y (.plain (Challenge.receipt n)) x) :
    M.hist.Known n := by cases a with | external _ e => exact e

theorem Available.get_marker {F : Ground} {Y : Name}
    (a : Available T M y (.marker (.const Y) F) m) :
    ∃ A E, Y = .decl m ∧ F = A.family T.lang E ∧ M.cells m = .mark A E ∧
      A.rank+3 < T.colors ∧ M.graph.Edge (A.rank+3) m y := by
  cases a with
  | @marker m A E hit cap edge => exact ⟨A,E,rfl,rfl,hit,cap,edge⟩

theorem Available.get_token
    (a : Available T M y (.plain (.mem (.lit n) (.const (.decl m)))) x) :
    ∃ z, M.cells x = .token m n z ∧ M.graph.Edge 1 x y := by
  cases a with
  | token hit edge => exact ⟨_,hit,edge⟩

theorem Available.get_closure {A B : Ground}
    (a : Available T M y (.plain (.neg A B)) x) :
    ∃ d, M.cells x = .closure d ∧ d.type T = .neg A B ∧
      M.graph.Edge ((Formula.neg A B).rank+1) x y := by
  cases a with
  | closure hit ty _ edge => exact ⟨_,hit,ty,edge⟩

/-- Local tests on a list of formal slots, without evaluating any body. -/
inductive Values (T : Task) (M : Board) (y : Nat) (E : Env) : Ctx → Refs → Prop where
  | nil : Values T M y E [] []
  | cons {s : Slot Unit} {x : Nat} {Γ : Ctx} {xs : Refs} : Available T M y (s.gr T.lang E) x →
      Values T M y E Γ xs → Values T M y E (s::Γ) (x::xs)

theorem Values.split {s : Slot Unit} (a : Values T M y E (s :: Γ) xs) :
    ∃ i l, xs = i::l ∧ Available T M y (s.gr T.lang E) i ∧ Values T M y E Γ l := by
  cases a with
  | cons v vs => exact ⟨_,_,rfl,v,vs⟩

theorem Values.raise (a : Values T M y E Γ xs) (p : Param) :
    Values T M y (p::E) (raiseCtx Γ) xs := by
  induction a with
  | nil => exact .nil
  | cons v _ ih =>
    apply Values.cons _ ih
    rw [Slot.gr_up]
    exact v

theorem Values.get (a : Values T M y E Γ xs) (i : Nat) :
    Available T M y ((Γ[i]?.getD (.plain .truth)).gr T.lang E) (xs[i]?.getD 0) := by
  induction a generalizing i with
  | nil => exact .eqn 0 (Nat.zero_le _)
  | cons v _ ih =>
    cases i with
    | zero => exact v
    | succ i => exact ih i

theorem Values.select (a : Values T M y E Γ xs) (is : List Nat) :
    Values T M y E (selectCtx Γ is) (indexList xs 0 is) := by
  induction is with
  | nil => exact .nil
  | cons i is ih => exact .cons (a.get i) ih

theorem Values.fixed (a : Values T M y E Γ xs) {f : Nat → Nat}
    (h : ∀ i, i ≤ y → f i = i) : xs.map f = xs := by
  induction a with
  | nil => rfl
  | cons v _ ih => rw [List.map_cons, h _ v.le, ih]

end FiniteCopy
