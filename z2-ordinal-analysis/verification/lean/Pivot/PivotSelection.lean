import PivotDepth

/-! Selection of the canonical pivot and the numerical termination bound
for exposing another vertex of the same final column. -/
namespace FiniteCopy.Graph

variable {G : Graph} {a b x y j k r t h n : Nat}

/-- A bound on all non-auxiliary rows. -/
def Height (G : Graph) (h : Nat) : Prop :=
  ∀ ⦃j x y⦄, G.Edge j x y → j ≤ h

theorem clique_height (h b : Nat) : (clique h b).Height h :=
  fun _ _ _ e => (clique_edge.mp e).2.2

theorem Height.copy (bound : G.Height h) (a r t : Nat) : (G.copy a r t).Height h := by
  intro j x y xy
  by_cases l : Local a G.last x y
  · exact bound (((copy_local l).mp xy).2.2)
  exact bound (((copy_cross l).mp xy).2.2.2.1)

/-- Highest available row and its nearest parent. -/
structure Top (G : Graph) (a r : Nat) : Prop where
  pos : 0 < r
  edge : G.Edge r a G.last
  highest : ∀ ⦃k x⦄, G.Edge k x G.last → k ≤ r
  nearest : ∀ ⦃x⦄, G.Edge r x G.last → x ≤ a

private def greatest (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if p (n+1) then n+1 else greatest p n

private theorem greatest_spec {p : Nat → Bool} {i n : Nat} (le : i ≤ n) (yes : p i) :
    p (greatest p n) ∧ i ≤ greatest p n ∧ greatest p n ≤ n := by
  induction n with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    exact ⟨yes, Nat.le_refl _, Nat.le_refl _⟩
  | succ n ih =>
    rw [greatest]
    split
    · exact ⟨by assumption, le, Nat.le_refl _⟩
    next no =>
      have sn : i ≠ n+1 := fun h => no (h ▸ yes)
      obtain ⟨q,l,m⟩ := ih (by omega)
      exact ⟨q,l,by omega⟩

def parent (G : Graph) (r : Nat) : Nat :=
  greatest (fun x => decide (G.Edge r x G.last)) G.last

theorem parent_spec (e : G.Edge r a G.last) :
    G.Edge r (G.parent r) G.last ∧ a ≤ G.parent r := by
  have hit : (fun x => decide (G.Edge r x G.last)) a = true := decide_eq_true e
  have s := greatest_spec (p := fun x => decide (G.Edge r x G.last)) (Nat.le_of_lt e.lt) hit
  exact ⟨of_decide_eq_true s.1, s.2.1⟩

def highest (G : Graph) (h : Nat) :=
  greatest (fun j => decide (G.Edge j (G.parent j) G.last)) h

theorem highest_spec (bound : G.Height h) (e : G.Edge r a G.last) :
    G.Edge (G.highest h) (G.parent (G.highest h)) G.last ∧ r ≤ G.highest h := by
  have hit : (fun j => decide (G.Edge j (G.parent j) G.last)) r = true :=
    decide_eq_true (parent_spec e).1
  have s := greatest_spec (p := fun j => decide (G.Edge j (G.parent j) G.last)) (bound e) hit
  exact ⟨of_decide_eq_true s.1, s.2.1⟩

theorem selected_top (bound : G.Height h) (pos : 0 < r) (e : G.Edge r a G.last) :
    G.Top (G.parent (G.highest h)) (G.highest h) where
  pos := Nat.lt_of_lt_of_le pos (highest_spec bound e).2
  edge := (highest_spec bound e).1
  highest _ _ edge := (highest_spec bound edge).2
  nearest _ edge := (parent_spec edge).2

/-- Last-column depth code in base one more than the last vertex.
The arguments select the starting row and the number of rows. -/
def measure (G : Graph) (j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => G.depth j G.last * (G.last+1)^n + G.measure (j+1) n

theorem measure_lt (G : Graph) (j n : Nat) : G.measure j n < (G.last+1)^n := by
  induction n generalizing j with
  | zero => rw [measure, Nat.pow_zero]; omega
  | succ n ih =>
    have a := ih (j+1)
    have b := Nat.mul_le_mul_right ((G.last+1)^n) (G.depth_le j G.last)
    rw [measure, Nat.pow_succ, Nat.mul_comm _ (G.last+1), Nat.succ_mul]
    omega

theorem Forest.measure_drop (f : G.Forest) (pivot : G.Edge k a G.last)
    (jk : j ≤ k) (kj : k < j+n) :
    (G.copy a k G.last).measure j n < G.measure j n := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [measure, measure]
    change (G.copy a k G.last).depth j G.last * (G.last+1)^n + _ <
      G.depth j G.last * _ + _
    rcases Nat.eq_or_lt_of_le jk with eq|lt
    · subst j
      have h₁ := Nat.mul_le_mul_right ((G.last+1)^n) (f.depth_drop pivot (Nat.le_refl _))
      rw [Nat.succ_mul] at h₁
      have h₂ : (G.copy a k G.last).measure (k+1) n < (G.last+1)^n :=
        measure_lt _ _ _
      omega
    have eq := depth_eq (fun x => f.copy_below (x := x) pivot (Nat.le_refl _) lt)
    rw [eq]
    exact Nat.add_lt_add_left (ih (by omega) (by omega)) _

/-- Reset at a distinct top pivot. The desired edge survives the reset. -/
theorem Forest.survives (f : G.Forest) (e : G.Edge r x G.last) (top : G.Top a k)
    (diff : ¬ (a = x ∧ k = r)) : (G.copy a k G.last).Edge r x G.last := by
  rcases Nat.eq_or_lt_of_le (top.highest e) with eq|lt
  · subst r
    have le := top.nearest e
    have ne : a ≠ x := fun w => diff ⟨w,rfl⟩
    have lt : x < a := by omega
    rw [copy_above top.edge.lt (Nat.le_refl _) (Nat.le_refl _)]
    exact (f.chain top.edge lt).mpr e
  exact (f.copy_below top.edge (Nat.le_refl _) lt).mpr e

end FiniteCopy.Graph
