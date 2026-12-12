import PivotLedger

/-! Finite tests on records and their invariance when a block is relocated. -/
namespace FiniteCopy

structure Access (M N : Board) (y z k : Nat) (f : Nat → Nat) : Prop where
  endpoint : f y ≤ z
  lower : ∀ i, i < y → f i < z
  cells : ∀ i, i < y → N.cells (f i) = (M.cells i).move f
  hist : ∀ {n}, M.hist.Known n → N.hist.Known n
  edge : ∀ {j i}, j < k → M.graph.Edge j i y → N.graph.Edge j (f i) z

variable {T : Task} {M N : Board} {y z x k : Nat} {f : Nat → Nat} {s : Slot Name}
  {E : Env} {Γ : Ctx} {xs : Refs} {d : Body} {c : Cell}

theorem Access.le (p : Access M N y z k f) (e : x ≤ y) : f x ≤ z := by
  rcases Nat.eq_or_lt_of_le e with rfl|lt
  · exact p.endpoint
  exact Nat.le_of_lt (p.lower _ lt)

theorem Available.transport (a : Available T M y s x)
    (p : Access M N y z k f) (sk : s.row < k) :
    Available T N z (s.move f) (f x) := by
  cases a with
  | eqn n i => exact .eqn n (p.le i)
  | external le hit => exact .external (p.le le) (p.hist hit)
  | @token m n i v hit edge =>
    have stored := p.cells _ edge.lt
    rw [hit, Cell.move] at stored
    exact .token stored (p.edge sk edge)
  | @closure A B i b hit ty cap edge =>
    have stored := p.cells _ edge.lt
    rw [hit, Cell.move] at stored
    rw [Slot.move, Formula.neg_move]
    have ty' := Body.type_move T b f
    rw [ty, Formula.neg_move] at ty'
    apply Available.closure stored ty'
    · simpa only [←Formula.neg_move, Formula.move_rank] using cap
    simpa only [←Formula.neg_move, Formula.move_rank, Slot.row] using p.edge sk edge
  | @marker m D E hit cap edge =>
    have stored := p.cells _ edge.lt
    rw [hit, Cell.move] at stored
    rw [Slot.move, ← Formula.family_move]
    rw [Slot.row, Formula.family_rank] at sk
    exact .marker stored cap (p.edge sk edge)

theorem Available.retain (a : Available T M y s x) (p : Access M N y z k id)
    (sk : s.row < k) : Available T N z s x := by
  simpa only [Slot.move_id, id_eq] using a.transport p sk

theorem Available.keep (a : Available T M y s x) (p : Access M N y z T.colors id) :
    Available T N z s x := a.retain p a.row_lt

theorem Values.transport (a : Values T M y E Γ xs) (p : Access M N y z T.colors f) :
    Values T N z (E.move f) Γ (xs.map f) := by
  induction a with
  | nil => exact .nil
  | cons v _ ih =>
    refine .cons ?_ ih
    rw [Slot.gr_move]
    exact v.transport p v.row_lt

theorem Values.keep (a : Values T M y E Γ xs) (p : Access M N y z T.colors id) :
    Values T N z E Γ xs := by
  simpa only [Env.move_id, List.map_id] using a.transport p

def Body.Checked (T : Task) (M : Board) (y : Nat) : Body → Prop
  | .bind Γ A B E xs c =>
      E.Before y ∧ Values T M y E Γ xs ∧ Proves T.arith (sources A B Γ) c ∧
        c.maxRow < T.colors
  | .unary Γ A E xs c =>
      E.Before y ∧ Values T M y E Γ xs ∧ Proves T.arith (.plain A :: Γ) c ∧
        c.maxRow < T.colors
  | .root | .oracle => True

theorem Body.Checked.transport (a : d.Checked T M y) (p : Access M N y z T.colors f) :
    (d.move f).Checked T N z := by
  cases d with
  | root | oracle => trivial
  | bind | unary =>
    rw [Checked] at a
    exact ⟨a.1.move p.lower, a.2.1.transport p, a.2.2⟩

theorem Body.Checked.keep (a : d.Checked T M y) (p : Access M N y z T.colors id) :
    d.Checked T N z := by simpa only [Body.move_id] using a.transport p

/-- Every token is registered at the actual unique marker for its set. -/
def Cell.Checked (T : Task) (M : Board) (y : Nat) : Cell → Prop
  | .blank => True
  | .mark D E => E.Before y ∧ D.rank+3 < T.colors
  | .token m n x => ∃ D E, M.cells m = .mark D E ∧ D.rank+3 < T.colors ∧
      M.graph.Edge (D.rank+3) m y ∧
      Available T M y (.plain ((D.family T.lang E).atArg T.lang (.atNum n))) x
  | .closure d => d.Checked T M y ∧ (d.type T).rank+1 < T.colors ∧
      M.graph.Room T.colors y d.grade

/-- All individual fields, including room, survive a finite relocation. -/
theorem Cell.Checked.transport (a : c.Checked T M y) (p : Access M N y z T.colors f)
    (room : ∀ n, M.graph.Room T.colors y n → N.graph.Room T.colors z n) :
    (c.move f).Checked T N z := by
  cases c with
  | blank => trivial
  | mark D E =>
    rw [Checked] at a
    exact ⟨a.1.move p.lower, a.2⟩
  | closure d =>
    rw [Checked] at a
    rw [move, Checked, Body.type_move, Formula.move_rank, Body.grade_move]
    exact ⟨a.1.transport p, a.2.1, room _ a.2.2⟩
  | token m n x =>
    rw [Checked] at a
    obtain ⟨D,E,hit,cap,edge,val⟩ := a
    have stored := p.cells m edge.lt
    rw [hit, Cell.move] at stored
    refine ⟨D,E.move f,stored,cap,p.edge cap edge,?_⟩
    rw [Formula.family_move]
    have v := val.transport p val.row_lt
    rw [Slot.move, ←Formula.at_move] at v
    exact v

structure Board.Checked (T : Task) (M : Board) : Prop where
  forest : M.graph.Forest
  colors : M.graph.Height T.colors
  history : M.hist.Good T.lang T.testId
  valid : ∀ i, i < M.last → (M.cells i).Checked T M i

/-- A complete old prefix including the edges into the retained last point. -/
structure Inclusion (M N : Board) (endAt : Nat) (f : Nat → Nat) : Prop where
  increasing : ∀ i j, i < j → j ≤ endAt → f i < f j
  cells : ∀ i, i < endAt → N.cells (f i) = (M.cells i).move f
  hist : ∀ {n}, M.hist.Known n → N.hist.Known n
  edge : ∀ {i j r}, j ≤ endAt → M.graph.Edge r i j → N.graph.Edge r (f i) (f j)

theorem Inclusion.access (p : Inclusion M N y f) (l : x ≤ y) (k : Nat) :
    Access M N x (f x) k f where
  endpoint := Nat.le_refl _
  lower i lt := p.increasing i x lt l
  cells i lt := p.cells i (Nat.lt_of_lt_of_le lt l)
  hist := p.hist
  edge _ e := p.edge l e

theorem Inclusion.check (p : Inclusion M N y f)
    (a : (M.cells x).Checked T M x) (l : x < y) :
    (N.cells (f x)).Checked T N (f x) := by
  rw [p.cells x l]
  exact a.transport (p.access (Nat.le_of_lt l) _) fun _ room =>
    room.map fun _ _ le e => p.edge (Nat.le_trans le (Nat.le_of_lt l)) e

theorem Body.Checked.fixed (a : d.Checked T M y)
    (h : ∀ i, i ≤ y → f i = i) : d.move f = d := by
  cases d with
  | root | oracle => rfl
  | bind | unary =>
    rw [Checked] at a
    rw [move, a.1.fixed (f := f) (fun i l => h i (Nat.le_of_lt l)), a.2.1.fixed h]

theorem Cell.Checked.fixed (a : c.Checked T M y)
    (h : ∀ i, i ≤ y → f i = i) : c.move f = c := by
  cases c with
  | blank => rfl
  | mark D E =>
    rw [Checked] at a
    rw [move, a.1.fixed (f := f) (fun i l => h i (Nat.le_of_lt l))]
  | closure d =>
    rw [Checked] at a
    rw [move, a.1.fixed h]
  | token m n x =>
    rw [Checked] at a
    obtain ⟨_,_,_,_,edge,val⟩ := a
    rw [move, h m (Nat.le_of_lt edge.lt), h x val.le]

end FiniteCopy
