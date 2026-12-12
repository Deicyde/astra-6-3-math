import PivotControl

/-! Invocation and unpacking. The row comes from the referenced record. -/
namespace FiniteCopy
open Formula Graph

def Board.fetch (M : Board) (f : Nat) : Body :=
  match M.cells f with
  | .closure d => d
  | _ => .root

namespace Effect

def invoke (T : Task) (M : Board) (f : Nat) (p : Param) (x y : Nat) : Effect :=
  let d := M.fetch f
  ⟨.invoke M.graph f ((d.type T).rank+1), M.cells, d.enter p x y⟩

def expose (M : Board) (m t f : Nat) : Effect :=
  ⟨.opening M.graph m (M.keyRow m) t, M.replica m,
    .send f (.atNum 0) (shift m M.last (M.field t)) 0⟩

variable {T : Task} {M : Board} {x y f m t n : Nat}
  {p : Param} {A B F : Ground} {Y : Name}

theorem invoke_valid (ok : M.Checked T) (early : p.set.Before M.last)
    (callee : Available T M M.last (.plain (.neg A B)) f)
    (left : Available T M M.last (.plain (A.atArg T.lang p)) x)
    (right : Available T M M.last (.plain (B.atArg T.lang p)) y) :
    (invoke T M f p x y).Valid T M := by
  obtain ⟨d,hit,ty,edge⟩ := callee.get_closure
  have stored := ok.valid f edge.lt
  rw [hit, Cell.Checked] at stored
  let r := (neg A B).rank+1
  have pos : 0 < r := Nat.zero_lt_succ _
  have args := Board.invoke_args ok edge
  have data := stored.1.keep (Board.invoke_captures edge T.colors)
  have l := left.retain args (by rw [Slot.row, atArg_rank, rank]; omega)
  have z := right.retain args (by rw [Slot.row, atArg_rank, rank]; omega)
  have read : M.fetch f = d := by rw [Board.fetch, hit]
  dsimp only [invoke]
  rw [read, ty]
  refine ⟨Action.invoke_valid pos edge, Board.invoke_checked ok pos edge,
    data.enter ty early l z, ?_⟩
  change (M.invoke f r).graph.Room T.colors M.last (d.enter p x y).grade
  rw [Body.enter_grade]
  exact stored.2.2.invoked edge.lt r

theorem expose_valid (ok : M.Checked T)
    (key : Available T M M.last (.marker (.const Y) F) m)
    (receipt : Available T M M.last (.plain (.mem (.lit n) (.const Y))) t)
    (caller : Available T M M.last (.plain (kont (F.atArg T.lang (.atNum n)))) f) :
    (expose M m t f).Valid T M := by
  obtain ⟨act,check,call,payload,normal⟩ := Board.expose_checked ok key receipt caller
  refine ⟨act,check,?_, Room.zero _ _ _⟩
  refine .send (A := (F.atArg T.lang (.atNum n)).up) (B := .truth)
    (by trivial) call ?_ (.eqn 0 (Nat.zero_le _))
  rw [up_at, normal]
  exact payload

end Effect

end FiniteCopy
