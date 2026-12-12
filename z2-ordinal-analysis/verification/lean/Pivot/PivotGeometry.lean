import PivotForest

/-! Positions and edges used by allocation, invocation and witness opening. -/
namespace FiniteCopy.Graph

variable {G : Graph} {a b x y i l j r t : Nat}

/-- Head of the (i+1)-st copy. Index zero is the first new position. -/
def head (a b i : Nat) := b + (b - a) * i

/-- Relocate an old position before b into copy 1, fixing the prefix. -/
def shift (a b x : Nat) := if x < a then x else x + (b - a)

@[simp] theorem head_zero (a b : Nat) : head a b 0 = b := by
  simp only [head, Nat.mul_zero, Nat.add_zero]

theorem head_as_place (ab : a < b) (i : Nat) : head a b i = place a b (i+1) a := by
  rw [head, place, Nat.mul_succ]
  omega

theorem head_le (a b i : Nat) : b ≤ head a b i :=
  Nat.le_add_right _ _

theorem head_lt (ab : a < b) (il : i < l) : head a b i < head a b l :=
  Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left il (by omega)) _

theorem head_mono (a b : Nat) (il : i ≤ l) : head a b i ≤ head a b l :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ il) _

theorem head_block (ab : a < b) (i : Nat) : block a b (head a b i) = i+1 := by
  rw [head_as_place ab, block_place (Nat.le_refl _) ab]

theorem head_old (ab : a < b) (i : Nat) : old a b (head a b i) = a := by
  rw [head_as_place ab, old_place (Nat.le_refl _) ab]

theorem shift_as_place (ax : a ≤ x) (b : Nat) : shift a b x = place a b 1 x := by
  rw [shift, if_neg (Nat.not_lt_of_ge ax), place, Nat.mul_one]

theorem shift_block (ax : a ≤ x) (xb : x < b) : block a b (shift a b x) = 1 := by
  rw [shift_as_place ax, block_place ax xb]

theorem shift_old (ab : a < b) (xb : x < b) : old a b (shift a b x) = x := by
  by_cases h : x < a
  · rw [shift, if_pos h, old_fixed ab xb]
  have ax := Nat.le_of_not_gt h
  rw [shift_as_place ax, old_place ax xb]

theorem shift_lt (a b : Nat) (xy : x < y) : shift a b x < shift a b y := by
  unfold shift
  split <;> split <;> omega

theorem shift_ge (ab : a < b) (ax : a ≤ x) : b ≤ shift a b x := by
  rw [shift, if_neg (Nat.not_lt_of_ge ax)]
  omega

theorem shift_earlier (xa : x < a) (b : Nat) : shift a b x = x := by
  rw [shift, if_pos xa]

theorem copy_prefix (ab : a < G.last) (yt : y ≤ t) (yb : y < G.last) :
    (G.copy a r t).Edge j x y ↔ G.Edge j x y := by
  by_cases xy : x < y
  · have xb := Nat.lt_trans xy yb
    have local' : Local a G.last x y := Or.inr ((block_zero ab xb).trans (block_zero ab yb).symm)
    rw [copy_local local', old_fixed ab xb, old_fixed ab yb]
    exact ⟨fun h => h.2.2, fun h => ⟨xy, yt, h⟩⟩
  exact ⟨fun h => (xy h.lt).elim, fun h => (xy h.lt).elim⟩

theorem copy_saved (ab : a < G.last) (ht : head a G.last i ≤ t)
    (xa : G.Edge j x a) : (G.copy a r t).Edge j x (head a G.last i) := by
  rw [copy_local (local_of_lt xa.lt), head_old ab, old_fixed ab (Nat.lt_trans xa.lt ab)]
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_trans xa.lt ab) (head_le _ _ _), ht, xa⟩

theorem Forest.incoming (f : G.Forest) (pivot : G.Edge r a G.last) (jr : j < r)
    (ht : head a G.last i ≤ t) (xb : G.Edge j x G.last) :
    (G.copy a r t).Edge j x (head a G.last i) := by
  by_cases xa : x < a
  · exact copy_saved pivot.lt ht ((f.chain (f.down (Nat.le_of_lt jr) pivot) xa).mpr xb)
  have neq : ¬ Local a G.last x (head a G.last i) := by
    unfold Local
    rw [block_zero pivot.lt xb.lt, head_block pivot.lt]
    omega
  rw [copy_cross neq, old_fixed pivot.lt xb.lt, head_old pivot.lt]
  exact ⟨Nat.lt_of_lt_of_le xb.lt (head_le _ _ _), ht, jr, xb, Or.inl rfl⟩

theorem Forest.head_edge (f : G.Forest) (pivot : G.Edge r a G.last) (jr : j < r)
    (il : i < l) (ht : head a G.last l ≤ t) :
    (G.copy a r t).Edge j (head a G.last i) (head a G.last l) := by
  have ab := pivot.lt
  have neq : ¬ Local a G.last (head a G.last i) (head a G.last l) := by
    have hi := head_le a G.last i
    unfold Local
    rw [head_block ab, head_block ab]
    omega
  rw [copy_cross neq, head_old ab, head_old ab]
  exact ⟨head_lt ab il, ht, jr, f.down (Nat.le_of_lt jr) pivot, Or.inl rfl⟩

theorem copy_shift (ab : a < G.last) (yb : y < G.last) (yt : shift a G.last y ≤ t)
    (xy : G.Edge j x y) :
    (G.copy a r t).Edge j (shift a G.last x) (shift a G.last y) := by
  have xb := Nat.lt_trans xy.lt yb
  have loc : Local a G.last (shift a G.last x) (shift a G.last y) := by
    by_cases xa : x < a
    · left
      rwa [shift_earlier xa]
    have ax := Nat.le_of_not_gt xa
    right
    rw [shift_block ax xb, shift_block (Nat.le_trans ax (Nat.le_of_lt xy.lt)) yb]
  rw [copy_local loc, shift_old ab xb, shift_old ab yb]
  exact ⟨shift_lt _ _ xy.lt, yt, xy⟩

/-- A reference to an arbitrary position of the old graph can be carried
to the image of a registered token. This includes callers later than the token. -/
theorem Forest.carry (f : G.Forest) (pivot : G.Edge r a G.last)
    (reg : G.Edge r a y) (yb : y < G.last) (jr : j < r) (xb : G.Edge j x G.last) :
    (G.copy a r (shift a G.last y)).Edge j x (shift a G.last y) := by
  have ab := pivot.lt
  have ay := Nat.le_of_lt reg.lt
  have ahead := shift_ge ab ay
  have lt := Nat.lt_of_lt_of_le xb.lt ahead
  by_cases xa : x < a
  · have reach := (f.chain (f.down (Nat.le_of_lt jr) pivot) xa).mpr xb
    rw [copy_local (local_of_lt xa), old_fixed ab xb.lt, shift_old ab yb]
    exact ⟨lt, Nat.le_refl _, f.trans reach (f.down (Nat.le_of_lt jr) reg)⟩
  have neq : ¬ Local a G.last x (shift a G.last y) := by
    unfold Local
    rw [block_zero ab xb.lt, shift_block ay yb]
    omega
  rw [copy_cross neq, old_fixed ab xb.lt, shift_old ab yb]
  exact ⟨lt, Nat.le_refl _, jr, xb, Or.inr (f.down (Nat.le_of_lt jr) reg)⟩

end FiniteCopy.Graph
