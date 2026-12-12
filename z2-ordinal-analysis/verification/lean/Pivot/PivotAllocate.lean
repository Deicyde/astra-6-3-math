import PivotEnter

/-! Finite allocation, including the empty batch for administrative rules. -/
namespace FiniteCopy

namespace Effect

open Graph Board

def allocate (T : Task) (M : Board) (n : Nat) (w : Nat → Cell) (c : Control) : Effect :=
  ⟨.allocate M.graph T.colors n, M.fill T.colors n w, c⟩

def one (T : Task) (M : Board) (b : Cell) (c : Control) : Effect :=
  allocate T M 1 (fun _ => b) c

def resume (T : Task) (M : Board) (E : Env) (xs : Refs) (c : Code) : Effect :=
  allocate T M 0 (fun _ => .blank) (.run E xs c)

variable {T : Task} {M N : Board} {d n : Nat} {w : Nat → Cell} {z : Control}
  {E : Env} {xs : Refs} {Γ : Ctx} {c : Code} {b : Cell}

theorem allocate_valid (ok : M.Checked T) (room : M.graph.Room T.colors M.last (d+1))
    (added : ∀ j, j < n → (w j).Checked T (M.alloc T.colors n w) (M.point T.colors j))
    (next : Ready T (M.alloc T.colors n w) z) (enough : z.grade ≤ d) :
    (allocate T M n w z).Valid T M :=
  ⟨Action.allocate_valid ok.forest (Nat.lt_trans (by decide : 0 < 5) T.space) room n,
    alloc_checked ok room added, next, (alloc_room ok room (Nat.le_refl n) w).reduce enough⟩

theorem resume_valid (ok : M.Checked T) (room : M.graph.Room T.colors M.last (c.grade+1))
    (early : E.Before M.last) (v : Values T M M.last E Γ xs)
    (pr : Proves T.arith Γ c) (sz : c.maxRow < T.colors) :
    (resume T M E xs c).Valid T M := by
  let w : Nat → Cell := fun _ => .blank
  have keep := alloc_access ok room (Nat.le_refl 0) w
  exact allocate_valid ok room (fun _ lt => False.elim (Nat.not_lt_zero _ lt))
    (.run (early.later keep.endpoint) (v.keep keep) pr sz) (Nat.le_refl _)

/-- The new cell is at the old endpoint. Captures can be checked there.
Every old value also survives to the new endpoint. -/
structure Single (T : Task) (M N : Board) (d : Nat) (b : Cell) : Prop where
  old : Access M N M.last M.last T.colors id
  next : Access M N M.last N.last T.colors id
  hit : N.cells M.last = b
  edge : ∀ {r}, r < T.colors → N.graph.Edge r M.last N.last
  space : N.graph.Room T.colors M.last d

theorem Single.lt (s : Single T M N d b) : M.last < N.last :=
  (s.edge (Nat.lt_trans (by decide : 0 < 5) T.space)).lt

theorem Single.closure {a : Body} (s : Single T M N d (.closure a))
    (low : (a.type T).rank+1 < T.colors) :
    Available T N N.last (.plain (a.type T)) M.last :=
  .of_body s.hit low (s.edge low)

theorem one_valid (ok : M.Checked T) (room : M.graph.Room T.colors M.last (d+1))
    (enough : z.grade ≤ d)
    (slots : ∀ N, Single T M N d b → b.Checked T N M.last ∧ Ready T N z) :
    (one T M b z).Valid T M := by
  let w : Nat → Cell := fun _ => b
  let N := M.alloc T.colors 1 w
  have h : Single T M N d b := by
    have old := alloc_access ok room (by decide : 0 ≤ 1) w
    have hit := alloc_hit ok room (by decide : 0 < 1) w
    have edge := fun {r} (lt : r < T.colors) =>
      alloc_edge ok room lt (by decide : 0 < 1) (Nat.le_refl 1) w
    have space := alloc_room ok room (by decide : 0 ≤ 1) w
    rw [point_zero] at old hit edge space
    exact ⟨old, alloc_access ok room (Nat.le_refl 1) w, hit, edge, space⟩
  obtain ⟨added,rd⟩ := slots N h
  refine allocate_valid ok room ?_ rd enough
  intro j lt
  rw [show j = 0 from by omega, point_zero]
  exact added

end Effect
end FiniteCopy
