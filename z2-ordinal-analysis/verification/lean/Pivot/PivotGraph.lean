import Init

/-! Numerical coordinates for nonempty ordered graphs.  Row zero below is the
auxiliary strict order.  Row j+1 is color j of the paper.  The proof machine
only truncates at endpoints at or beyond the old last position. -/
namespace FiniteCopy

structure Graph where
  last : Nat
  mark : Nat → Nat → Nat → Bool

namespace Graph

def Edge (G : Graph) (j x y : Nat) : Prop :=
  x < y ∧ y ≤ G.last ∧ G.mark j x y = true

instance (G : Graph) (j x y : Nat) : Decidable (G.Edge j x y) := by
  unfold Edge
  infer_instance

variable {G : Graph} {a b x y z j k r t : Nat}

theorem Edge.lt (xy : G.Edge j x y) : x < y := xy.1

theorem Edge.le_last (xy : G.Edge j x y) : y ≤ G.last := xy.2.1

/-- The three row conditions and the auxiliary row of the graph presentation. -/
structure Forest (G : Graph) : Prop where
  zero : ∀ {x y}, x < y → y ≤ G.last → G.Edge 0 x y
  down : ∀ {j k x y}, j ≤ k → G.Edge k x y → G.Edge j x y
  chain : ∀ {j x y z}, G.Edge j y z → x < y → (G.Edge j x y ↔ G.Edge j x z)
  interval : ∀ {j x y z}, G.Edge (j+1) x z → x < y → G.Edge j y z → G.Edge (j+1) x y

theorem Forest.trans (f : G.Forest) (xy : G.Edge j x y) (yz : G.Edge j y z) :
    G.Edge j x z := (f.chain yz xy.lt).mp xy

/-- Complete in h colors, with one auxiliary order row. Width is b+1. -/
def clique (h b : Nat) : Graph := ⟨b, fun j _ _ => decide (j ≤ h)⟩

@[simp] theorem clique_edge {h : Nat} :
    (clique h b).Edge j x y ↔ x < y ∧ y ≤ b ∧ j ≤ h := by
  simp only [Edge, clique, decide_eq_true_eq]

theorem clique_forest (h b : Nat) : (clique h b).Forest where
  zero xy by' := clique_edge.mpr ⟨xy, by', Nat.zero_le _⟩
  down jk xy := by
    rw [clique_edge] at xy ⊢
    exact ⟨xy.1, xy.2.1, Nat.le_trans jk xy.2.2⟩
  chain yz xy := by
    rw [clique_edge] at yz ⊢
    rw [clique_edge]
    omega
  interval xz xy yz := by
    rw [clique_edge] at xz yz ⊢
    omega

/-- The number of the copy containing x. The prefix has value zero. -/
def block (a b x : Nat) : Nat := (x - a) / (b - a)

/-- The old vertex of which x is a copy. Prefix positions are fixed. -/
def old (a b x : Nat) : Nat :=
  if x < a then x else a + (x - a) % (b - a)

/-- Position of the old vertex x in copy i. -/
def place (a b i x : Nat) : Nat := x + (b - a) * i

theorem block_mono (a b : Nat) (h : x ≤ y) : block a b x ≤ block a b y :=
  Nat.div_le_div_right (Nat.sub_le_sub_right h _)

theorem block_zero (ab : a < b) (xb : x < b) : block a b x = 0 :=
  Nat.div_eq_of_lt (by omega)

theorem old_lt (ab : a < b) (x : Nat) : old a b x < b := by
  unfold old
  have h := Nat.mod_lt (x - a) (show 0 < b - a by omega)
  split <;> omega

theorem old_fixed (ab : a < b) (xb : x < b) : old a b x = x := by
  unfold old
  rw [Nat.mod_eq_of_lt (show x - a < b - a by omega)]
  split <;> omega

theorem old_ge (ax : a ≤ x) (b : Nat) : a ≤ old a b x := by
  rw [old, if_neg (Nat.not_lt_of_ge ax)]
  omega

theorem place_old (ab : a < b) (x : Nat) :
    place a b (block a b x) (old a b x) = x := by
  by_cases xa : x < a
  · rw [old_fixed ab (by omega), block_zero ab (by omega), place, Nat.mul_zero, Nat.add_zero]
  · rw [old, if_neg xa, place, block]
    have h := Nat.mod_add_div (x - a) (b - a)
    omega

theorem block_place (ax : a ≤ x) (xb : x < b) (i : Nat) :
    block a b (place a b i x) = i := by
  unfold block place
  rw [show x + (b-a)*i - a = x - a + (b-a)*i by omega,
    Nat.add_mul_div_left _ _ (show 0 < b - a by omega),
    Nat.div_eq_of_lt (show x - a < b - a by omega), Nat.zero_add]

theorem old_place (ax : a ≤ x) (xb : x < b) (i : Nat) :
    old a b (place a b i x) = x := by
  have h := place_old (show a < b by omega) (place a b i x)
  rw [block_place ax xb] at h
  exact Nat.add_right_cancel h

def Local (a b x y : Nat) : Prop := x < a ∨ block a b x = block a b y

instance : Decidable (Local a b x y) := by unfold Local; infer_instance

theorem local_of_lt (xa : x < a) : Local a b x y := Or.inl xa

theorem local_of_same (h : block a b x = block a b y) : Local a b x y := Or.inr h

theorem Local.old_lt (loc : Local a b x y) (ab : a < b) (xy : x < y) :
    old a b x < old a b y := by
  rcases loc with h|h
  · rw [old_fixed ab (show x < b by omega)]
    by_cases ya : y < a
    · rw [old_fixed ab (show y < b by omega)]
      exact xy
    · exact Nat.lt_of_lt_of_le h (old_ge (by omega) b)
  · have hx := place_old ab x
    have hy := place_old ab y
    rw [h] at hx
    unfold place at hx hy
    omega

theorem Local.split (h : Local a b x z) (xy : x < y) (yz : y < z) :
    Local a b x y ∧ (x < a ∨ Local a b y z) := by
  rcases h with h|h
  · exact ⟨Or.inl h, Or.inl h⟩
  · have h₁ := block_mono a b (Nat.le_of_lt xy)
    have h₂ := block_mono a b (Nat.le_of_lt yz)
    exact ⟨Or.inr (by omega), Or.inr (Or.inr (by omega))⟩

theorem Local.join (h : Local a b x y) (i : Local a b y z) (xy : x < y) :
    Local a b x z := by
  rcases h with h|h
  · exact Or.inl h
  rcases i with i|i
  · exact Or.inl (by omega)
  · exact Or.inr (h.trans i)

theorem outside_left (h : ¬ Local a b x y) : a ≤ x :=
  Nat.le_of_not_gt (fun t => h (Or.inl t))

theorem outside_right (h : ¬ Local a b x y) (xy : x < y) : a ≤ y :=
  Nat.le_trans (outside_left h) (Nat.le_of_lt xy)

def Over (G : Graph) (j a y : Nat) : Prop := y = a ∨ G.Edge j a y

instance : Decidable (G.Over j a y) := by unfold Over; infer_instance

theorem Forest.over (f : G.Forest) (ab : G.Edge j a b) (xb : G.Edge j x b) (ax : a ≤ x) :
    G.Over j a x := by
  rcases Nat.eq_or_lt_of_le ax with rfl|lt
  · exact Or.inl rfl
  exact Or.inr ((f.chain xb lt).mpr ab)

theorem Forest.earlier (f : G.Forest) (rel : G.Over j a y) (xa : x < a) :
    G.Edge j x y ↔ G.Edge j x a := by
  rcases rel with rfl|h
  · rfl
  exact (f.chain h xa).symm

theorem Forest.over_iff (f : G.Forest) (yz : G.Edge j y z) (ay : a ≤ y) :
    G.Over j a y ↔ G.Over j a z := by
  rcases Nat.eq_or_lt_of_le ay with rfl|lt
  · exact ⟨fun _ => Or.inr yz, fun _ => Or.inl rfl⟩
  have hz := Nat.lt_trans lt yz.lt
  simp only [Over, Nat.ne_of_gt lt, Nat.ne_of_gt hz, false_or]
  exact f.chain yz lt

/-- Copy at a into G.last on row r. Retain positions through t. -/
def copy (G : Graph) (a r t : Nat) : Graph :=
  ⟨t, fun j x y =>
    if Local a G.last x y then decide (G.Edge j (old a G.last x) (old a G.last y))
    else decide (j < r ∧ G.Edge j (old a G.last x) G.last ∧ G.Over j a (old a G.last y))⟩

theorem copy_local (h : Local a G.last x y) :
    (G.copy a r t).Edge j x y ↔
      x < y ∧ y ≤ t ∧ G.Edge j (old a G.last x) (old a G.last y) := by
  rw [Edge]
  simp only [copy, if_pos h, decide_eq_true_eq]

theorem copy_cross (h : ¬ Local a G.last x y) :
    (G.copy a r t).Edge j x y ↔
      x < y ∧ y ≤ t ∧ j < r ∧ G.Edge j (old a G.last x) G.last ∧ G.Over j a (old a G.last y) := by
  rw [Edge]
  simp only [copy, if_neg h, decide_eq_true_eq]

end Graph

end FiniteCopy
