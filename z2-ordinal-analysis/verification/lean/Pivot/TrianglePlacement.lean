import PivotPrefixes
import PivotCounts

/-! A comparison between two finite words may skip arbitrary vertices.
When copying an interval, its gaps are copied in every occurrence. -/
namespace FiniteCopy.Graph

/-- A strictly increasing map on [0,b]. -/
structure Rising (b : Nat) (f : Nat → Nat) : Prop where
  lt : ∀ ⦃x y⦄, x < y → y ≤ b → f x < f y

variable {f : Nat → Nat} {a b x y z q u v : Nat}

theorem Rising.le (m : Rising b f) (p : x ≤ y) (l : y ≤ b) : f x ≤ f y := by
  rcases Nat.eq_or_lt_of_le p with rfl|lt
  · exact Nat.le_refl _
  exact Nat.le_of_lt (m.lt lt l)

theorem Rising.smaller (m : Rising b f) (l : y ≤ b) : Rising y f :=
  ⟨fun _ _ p r => m.lt p (Nat.le_trans r l)⟩

def tile (a b : Nat) (f : Nat → Nat) (x : Nat) : Nat :=
  place (f a) (f b) (block a b x) (f (old a b x))

theorem tile_prefix (ab : a < b) (p : x < a) (f : Nat → Nat) : tile a b f x = f x := by
  have xb := Nat.lt_trans p ab
  rw [tile,block_zero ab xb,old_fixed ab xb,place,Nat.mul_zero,Nat.add_zero]

theorem tile_early (m : Rising b f) (ab : a < b) (x : Nat) :
    tile a b f x < f a ↔ x < a := by
  by_cases l : x < a
  · rw [tile_prefix ab l]
    exact iff_of_true (m.lt l (Nat.le_of_lt ab)) l
  have v := m.le (old_ge (Nat.le_of_not_gt l) b) (Nat.le_of_lt (old_lt ab x))
  unfold tile place
  omega

theorem tile_block (m : Rising b f) (ab : a < b) (x : Nat) :
    block (f a) (f b) (tile a b f x) = block a b x := by
  by_cases l : x < a
  · rw [tile_prefix ab l,block_zero (m.lt ab (Nat.le_refl _))
        (m.lt (Nat.lt_trans l ab) (Nat.le_refl _)),block_zero ab (Nat.lt_trans l ab)]
  exact block_place (m.le (old_ge (Nat.le_of_not_gt l) b) (Nat.le_of_lt (old_lt ab x)))
    (m.lt (old_lt ab x) (Nat.le_refl _)) _

theorem tile_old (m : Rising b f) (ab : a < b) (x : Nat) :
    old (f a) (f b) (tile a b f x) = f (old a b x) := by
  by_cases l : x < a
  · rw [tile_prefix ab l,old_fixed (m.lt ab (Nat.le_refl _))
        (m.lt (Nat.lt_trans l ab) (Nat.le_refl _)),old_fixed ab (Nat.lt_trans l ab)]
  exact old_place (m.le (old_ge (Nat.le_of_not_gt l) b) (Nat.le_of_lt (old_lt ab x)))
    (m.lt (old_lt ab x) (Nat.le_refl _)) _

theorem tile_local (m : Rising b f) (ab : a < b) (x y : Nat) :
    Local (f a) (f b) (tile a b f x) (tile a b f y) ↔ Local a b x y := by
  rw [Local,Local,tile_early m ab,tile_block m ab,tile_block m ab]

theorem tile_lt (m : Rising b f) (ab : a < b) (xy : x < y) :
    tile a b f x < tile a b f y := by
  by_cases loc : Local a b x y
  · have p := m.lt (loc.old_lt ab xy) (Nat.le_of_lt (old_lt ab y))
    rcases loc with e|e
    · rw [tile_prefix ab e]
      rw [old_fixed ab (Nat.lt_trans e ab)] at p
      exact Nat.lt_of_lt_of_le p (Nat.le_add_right _ _)
    rw [tile,tile,e]
    exact place_increases _ _ _ p
  have xl := m.le (old_ge (outside_left loc) b) (Nat.le_of_lt (old_lt ab x))
  have yl := m.le (old_ge (outside_right loc xy) b) (Nat.le_of_lt (old_lt ab y))
  have ij := Nat.lt_of_le_of_ne (block_mono a b (Nat.le_of_lt xy))
    (fun e => loc (Or.inr e))
  exact place_earlier xl (m.lt (old_lt ab x) (Nat.le_refl _)) yl _ ij

/-- A bound valid even for a prefix vertex and when the digit is zero. -/
theorem tile_bound (m : Rising b f) (ab : a < b) (size : x < b+(b-a)*q) :
    tile a b f x < f b + (f b - f a) * q := by
  have l : block a b x ≤ q := by
    have bd : block a b x < q+1 := by
      apply (Nat.div_lt_iff_lt_mul (show 0 < b-a by omega)).mpr
      rw [Nat.mul_comm,Nat.mul_succ]
      omega
    omega
  have lim := Nat.mul_le_mul_left (f b - f a) l
  have sm := m.lt (old_lt ab x) (Nat.le_refl _)
  unfold tile place
  omega

end FiniteCopy.Graph
