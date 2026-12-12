import PivotBoard

/-! Actual copying of a declaration, its later records and a token's
payload. The original continuation remains at its old location. -/
namespace FiniteCopy.Board
open Graph Formula
variable {T : Task} {M : Board} {m t x y r n : Nat}

def replica (M : Board) (m y : Nat) : Cell :=
  if y < M.last then M.cells y
  else (M.cells (y - (M.last - m))).move (shift m M.last)

def opening (M : Board) (m r t : Nat) : Board :=
  M.after (.opening M.graph m r t) (M.replica m)

theorem replica_old (M : Board) (m : Nat) (x : Nat) (l : x < M.last) :
    M.replica m x = M.cells x := by rw [replica, if_pos l]

theorem replica_new (mb : m < M.last) (mx : m ≤ x) :
    M.replica m (shift m M.last x) = (M.cells x).move (shift m M.last) := by
  have ge := shift_ge mb mx
  rw [replica, if_neg (Nat.not_lt_of_ge ge), shift, if_neg (Nat.not_lt_of_ge mx),
    Nat.add_sub_cancel]

theorem replica_full (ok : M.Checked T) (mb : m < M.last) (xb : x < M.last) :
    M.replica m (shift m M.last x) = (M.cells x).move (shift m M.last) := by
  by_cases xm : x < m
  · rw [shift_earlier xm, replica_old M m x xb]
    exact ((ok.valid _ xb).fixed (f := shift m M.last)
      (fun _ l => shift_earlier (Nat.lt_of_le_of_lt l xm) _)).symm
  exact replica_new mb (Nat.le_of_not_gt xm)

theorem opening_inclusion (ok : M.Checked T) (mb : m < M.last) (tb : t < M.last)
    (r : Nat) : Inclusion M (M.opening m r t) t (shift m M.last) where
  increasing i j lt _ := shift_lt _ _ lt
  cells _ lt := replica_full ok mb (Nat.lt_trans lt tb)
  hist p := p
  edge := by
    intro i j k jt e
    have le : shift m M.last j ≤ shift m M.last t := by
      rcases Nat.eq_or_lt_of_le jt with rfl|lt
      · exact Nat.le_refl _
      exact Nat.le_of_lt (shift_lt _ _ lt)
    exact copy_shift mb (Nat.lt_of_le_of_lt jt tb) le e

theorem opening_access (ok : M.Checked T) (pivot : M.graph.Edge r m M.last)
    (reg : M.graph.Edge r m t) (tb : t < M.last) :
    Access M (M.opening m r t) M.last (shift m M.last t) r id where
  endpoint := shift_ge pivot.lt (Nat.le_of_lt reg.lt)
  lower _ ib := Nat.lt_of_lt_of_le ib (shift_ge pivot.lt (Nat.le_of_lt reg.lt))
  cells i ib := (replica_old M m i ib).trans (Cell.move_id _).symm
  hist p := p
  edge low e := ok.forest.carry pivot reg tb low e

theorem opening_checked (ok : M.Checked T) (pos : 0 < r)
    (pivot : M.graph.Edge r m M.last) (reg : M.graph.Edge r m t) (tb : t < M.last) :
    (M.opening m r t).Checked T := by
  refine after_checked ok (Action.opening_valid pos pivot reg tb) (replica_old _ _) ?_
  intro x bx xt
  change x < shift m M.last t at xt
  have mt := reg.lt
  rw [shift, if_neg (Nat.not_lt_of_ge (Nat.le_of_lt mt))] at xt
  let y := x - (M.last-m)
  have my : m ≤ y := by unfold y; omega
  have yt : y < t := by unfold y; omega
  have eq : shift m M.last y = x := by
    rw [shift, if_neg (Nat.not_lt_of_ge my)]
    unfold y
    omega
  have h := (opening_inclusion ok pivot.lt tb r).check (ok.valid _ (Nat.lt_trans yt tb)) yt
  rw [eq] at h
  exact h

def keyRow (M : Board) (m : Nat) :=
  match M.cells m with
  | .mark D _ => D.rank+3
  | _ => 0

def field (M : Board) (t : Nat) :=
  match M.cells t with
  | .token _ _ v => v
  | _ => 0

def expose (M : Board) (m t : Nat) := M.opening m (M.keyRow m) t

/-- The only input hypotheses are local checks on the three operands.
The returned caller and payload have their original types. -/
theorem expose_checked {Y : Name} {F : Ground} {c : Nat}
    (ok : M.Checked T) (key : Available T M M.last (.marker (.const Y) F) m)
    (receipt : Available T M M.last (.plain (.mem (.lit n) (.const Y))) t)
    (caller : Available T M M.last (.plain (kont (F.atArg T.lang (.atNum n)))) c) :
    let N := M.expose m t
    let V := F.atArg T.lang (.atNum n)
    (Action.opening M.graph m (M.keyRow m) t).Valid M.graph ∧ N.Checked T ∧
    Available T N N.last (.plain (kont V)) c ∧
    Available T N N.last (.plain V) (shift m M.last (M.field t)) ∧ V.norm T.lang = V := by
  obtain ⟨D,E,rfl,rfl,mark,_,pivot⟩ := key.get_marker
  obtain ⟨v,token,tEdge⟩ := receipt.get_token
  have tb := tEdge.lt
  have tok := ok.valid t tb
  rw [token, Cell.Checked] at tok
  obtain ⟨D',E',mark',_,reg,val⟩ := tok
  rw [mark] at mark'
  obtain ⟨rfl,rfl⟩ := Cell.mark.inj mark'
  have decl := ok.valid m pivot.lt
  rw [mark, Cell.Checked] at decl
  have pos : 0 < D.rank+3 := Nat.zero_lt_succ _
  have row : M.keyRow m = D.rank+3 := by rw [keyRow, mark]
  have value : M.field t = v := by rw [field, token]
  dsimp only [expose]
  rw [row, value]
  refine ⟨Action.opening_valid pos pivot reg tb, opening_checked ok pos pivot reg tb, ?_, ?_, ?_⟩
  · exact caller.retain (opening_access ok pivot reg tb) (by
      rw [Slot.row, rank_kont, atArg_rank, family_rank]
      omega)
  · have moved := val.transport
      ((opening_inclusion ok pivot.lt tb (D.rank+3)).access (Nat.le_refl _) T.colors) val.row_lt
    rw [Slot.move, ← at_move, ← family_move,
        decl.1.fixed (f := shift m M.last) (fun _ h => shift_earlier h _)] at moved
    exact moved
  rw [family_at, gr_norm]

end FiniteCopy.Board
