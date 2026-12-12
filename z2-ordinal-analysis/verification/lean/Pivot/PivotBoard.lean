import PivotTransport

/-! Concrete board updates. Blank filler vertices need no field tests. -/
namespace FiniteCopy.Board

open Graph
variable {T : Task} {M N : Board} {A : Action} {h d n i y r a t z k : Nat}
  {W : Nat → Cell}

def receive (M : Board) (L : Language) (i : Nat) : Board :=
  ⟨M.graph, M.cells, M.hist.push L i⟩

theorem receive_inclusion (M : Board) (L : Language) (i : Nat) :
    Inclusion M (M.receive L i) M.last id where
  increasing _ _ h _ := h
  cells j _ := (Cell.move_id (M.cells j)).symm
  hist old := old.push _ _
  edge _ old := old

theorem Checked.receive (ok : M.Checked T) (e : M.hist.Admits T.lang T.testId i) :
    (M.receive T.lang i).Checked T where
  forest := ok.forest
  colors := ok.colors
  history := ok.history.push e
  valid j lt := (receive_inclusion M T.lang i).check (ok.valid j lt) lt

def after (M : Board) (A : Action) (cells : Nat → Cell) : Board :=
  ⟨A.result M.graph, cells, M.hist⟩

theorem after_checked (ok : M.Checked T) (act : A.Valid M.graph) {w : Nat → Cell}
    (old : ∀ x, x < M.last → w x = M.cells x)
    (added : ∀ x, M.last ≤ x → x < A.through → (w x).Checked T (M.after A w) x) :
    (M.after A w).Checked T := by
  refine ⟨act.forest ok.forest, ok.colors.copy _ _ _, ok.history, ?_⟩
  intro x xend
  by_cases xb : x < M.last
  · have edge : ∀ {y j r}, j < M.last → M.graph.Edge r y j →
        (M.after A w).graph.Edge r y j := by
      intro y j r jb e
      exact (copy_prefix act.pivot.lt (Nat.le_trans (Nat.le_of_lt jb) act.before) jb).mpr e
    have m : Access M (M.after A w) x x T.colors id :=
      ⟨Nat.le_refl _, fun _ l => l,
        fun j jx => (old j (Nat.lt_trans jx xb)).trans (Cell.move_id _).symm,
        fun p => p, fun _ e => edge xb e⟩
    change (w x).Checked _ _ _
    rw [old _ xb, ←Cell.move_id (M.cells x)]
    exact (ok.valid _ xb).transport m (fun _ room => room.map (σ := id)
      (fun _ _ le e => edge (Nat.lt_of_le_of_lt le xb) e))
  exact added x (Nat.le_of_not_gt xb) xend

def point (M : Board) (h i : Nat) : Nat := head (M.graph.parent h) M.last i

def fill (M : Board) (h n : Nat) (w : Nat → Cell) (x : Nat) : Cell :=
  if x < M.last then M.cells x else
    let i := block (M.graph.parent h) M.last x - 1
    if i < n ∧ M.point h i = x then w i else .blank

def alloc (M : Board) (h n : Nat) (w : Nat → Cell) : Board :=
  M.after (.allocate M.graph h n) (M.fill h n w)

theorem point_zero (M : Board) (h : Nat) : M.point h 0 = M.last := head_zero _ _

theorem point_le (M : Board) (h i : Nat) : M.last ≤ M.point h i := head_le _ _ _

theorem point_mono (M : Board) (h : Nat) (le : i ≤ n) :
    M.point h i ≤ M.point h n := head_mono _ _ le

theorem alloc_end (M : Board) (h n : Nat) (w : Nat → Cell) :
    (M.alloc h n w).last = M.point h n := rfl

theorem fill_old (M : Board) (h n : Nat) (w : Nat → Cell) (y : Nat) (l : y < M.last) :
    M.fill h n w y = M.cells y := by rw [fill, if_pos l]

theorem alloc_hit (ok : M.Checked T) (room : M.graph.Room T.colors M.last (d+1))
    (l : i < n) (w : Nat → Cell) : (M.alloc T.colors n w).cells (M.point T.colors i) = w i := by
  have ab := (room.at_parent ok.forest).1.lt
  change M.fill T.colors n w (M.point T.colors i) = w i
  have bi : block (M.graph.parent T.colors) M.last (M.point T.colors i) = i+1 :=
    head_block ab _
  rw [fill, if_neg (Nat.not_lt_of_ge (M.point_le _ _)), bi]
  simp only [Nat.add_sub_cancel, l, and_self, if_true]

theorem alloc_access (ok : M.Checked T) (room : M.graph.Room T.colors M.last (d+1))
    (le : i ≤ n) (w : Nat → Cell) :
    Access M (M.alloc T.colors n w) M.last (M.point T.colors i) T.colors id where
  endpoint := M.point_le _ _
  lower _ lt := Nat.lt_of_lt_of_le lt (M.point_le _ _)
  cells j lt := (M.fill_old _ _ _ j lt).trans (Cell.move_id _).symm
  hist v := v
  edge low edge := ok.forest.incoming (room.at_parent ok.forest).1 low
    (M.point_mono T.colors le) edge

theorem alloc_edge (ok : M.Checked T) (room : M.graph.Room T.colors M.last (d+1))
    (low : r < T.colors) (lt : i < k) (le : k ≤ n) (w : Nat → Cell) :
    (M.alloc T.colors n w).graph.Edge r (M.point T.colors i) (M.point T.colors k) :=
  ok.forest.head_edge (room.at_parent ok.forest).1 low lt (M.point_mono T.colors le)

theorem alloc_room (ok : M.Checked T) (room : M.graph.Room T.colors M.last (d+1))
    (le : i ≤ n) (w : Nat → Cell) :
    (M.alloc T.colors n w).graph.Room T.colors (M.point T.colors i) d :=
  room.allocated ok.forest le

theorem alloc_checked (ok : M.Checked T) (room : M.graph.Room T.colors M.last (d+1))
    (added : ∀ j, j < n → (W j).Checked T (M.alloc T.colors n W) (M.point T.colors j)) :
    (M.alloc T.colors n W).Checked T := by
  refine after_checked ok
    (Action.allocate_valid ok.forest (Nat.lt_trans (by decide : 0 < 5) T.space) room n)
    (M.fill_old _ _ _) ?_
  intro x bx _
  rw [fill, if_neg (Nat.not_lt_of_ge bx)]
  dsimp only
  split
  · next e =>
    have p := added _ e.1
    rw [e.2] at p
    exact p
  trivial

def invoke (M : Board) (a r : Nat) := M.after (.invoke M.graph a r) M.cells

theorem invoke_checked (ok : M.Checked T) (pos : 0 < r)
    (hit : M.graph.Edge r a M.last) : (M.invoke a r).Checked T :=
  after_checked ok (Action.invoke_valid pos hit) (fun _ _ => rfl)
    (fun _ l lt => (Nat.not_lt_of_ge l lt).elim)

theorem invoke_captures (hit : M.graph.Edge r a M.last) (h : Nat) :
    Access M (M.invoke a r) a M.last h id where
  endpoint := Nat.le_of_lt hit.lt
  lower _ lt := Nat.lt_trans lt hit.lt
  cells _ _ := (Cell.move_id _).symm
  hist p := p
  edge := by
    intro j x _ e
    have le : head a M.graph.last 0 ≤ M.graph.last := by rw [head_zero]; exact Nat.le_refl _
    have old := copy_saved (r := r) hit.lt le e
    rw [head_zero] at old
    exact old

theorem invoke_args (ok : M.Checked T) (hit : M.graph.Edge r a M.last) :
    Access M (M.invoke a r) M.last M.last r id where
  endpoint := Nat.le_refl _
  lower _ lt := lt
  cells _ _ := (Cell.move_id _).symm
  hist p := p
  edge lt e := (ok.forest.copy_below hit (Nat.le_refl _) lt).mpr e

end FiniteCopy.Board
