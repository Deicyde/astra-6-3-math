import PivotCounts

/-! The ascending-cell formula for the depth of a copied vertex. -/
namespace FiniteCopy.Graph

variable {G : Graph} {a r j x y t k i : Nat}

theorem copy_within (ax : a ≤ x) (xy : x < y) (yb : y < G.last)
    (l : place a G.last k y ≤ t) :
    (G.copy a r t).Edge j (place a G.last k x) (place a G.last k y) ↔ G.Edge j x y := by
  have xb := Nat.lt_trans xy yb
  have ay := Nat.le_trans ax (Nat.le_of_lt xy)
  have loc := local_of_same ((block_place ax xb k).trans (block_place ay yb k).symm)
  rw [copy_local loc,old_place ax xb,old_place ay yb]
  exact ⟨fun e => e.2.2, fun e => ⟨place_increases _ _ _ xy,l,e⟩⟩

theorem copy_previous (ax : a ≤ x) (xb : x < G.last) (ay : a ≤ y) (yb : y < G.last)
    (l : place a G.last k y ≤ t) (ik : i < k) :
    (G.copy a r t).Edge j (place a G.last i x) (place a G.last k y) ↔
    (j < r ∧ G.Over j a y) ∧ G.Edge j x G.last := by
  have out : ¬ Local a G.last (place a G.last i x) (place a G.last k y) := by
    rintro (lt|eq)
    · unfold place at lt; omega
    rw [block_place ax xb,block_place ay yb] at eq
    exact (Nat.ne_of_lt ik) eq
  rw [copy_cross out,old_place ax xb,old_place ay yb]
  exact ⟨fun e => ⟨⟨e.2.2.1,e.2.2.2.2⟩,e.2.2.2.1⟩,
    fun e => ⟨place_earlier ax xb ay i ik,l,e.1.1,e.2,e.1.2⟩⟩

theorem copy_first (ay : a ≤ y) (yb : y < G.last) (l : place a G.last k y ≤ t) :
    (G.copy a r t).tally j (place a G.last k y) a = G.tally j y a := by
  apply tally_eq
  intro x xa
  rw [copy_local (local_of_lt xa),old_fixed (by omega : a < G.last) (by omega : x < G.last),
    old_place ay yb]
  exact ⟨fun h => h.2.2,fun e => ⟨by unfold place; omega,l,e⟩⟩

def increment (G : Graph) (a r j y : Nat) :=
  if j < r ∧ G.Over j a y then G.depth j G.last - G.depth j a else 0

theorem Forest.copy_runs (f : G.Forest) (e : G.Edge r a G.last)
    (ay : a ≤ y) (yb : y < G.last) (l : place a G.last k y ≤ t)
    (j : Nat) (ik : i ≤ k) :
    (G.copy a r t).tally j (place a G.last k y) (place a G.last i a) =
      G.tally j y a + i * G.increment a r j y := by
  induction i with
  | zero =>
    simpa only [place,Nat.mul_zero,Nat.add_zero,Nat.zero_mul] using
      (copy_first (r := r) (j := j) ay yb l)
  | succ i ih =>
    have ib := ih (by omega)
    rw [place_end e.lt,Nat.succ_mul,←Nat.add_assoc,←ib]
    by_cases asc : j < r ∧ G.Over j a y
    · rw [increment, if_pos asc]
      have w := tally_window (G := G.copy a r t) (F := G) (j := j) (d := (G.last-a)*i)
        (y := place a G.last k y) (z := G.last) (Nat.le_of_lt e.lt)
        (fun x ax xb => (copy_previous ax xb ay yb l ik).trans (and_iff_right asc))
      rw [f.tally_early (f.down (Nat.le_of_lt asc.1) e)] at w
      have lt := f.lt_depth (f.down (Nat.le_of_lt asc.1) e)
      change _ + _ = _ + G.depth j G.last at w
      unfold place at w ⊢
      omega
    rw [increment,if_neg asc,Nat.add_zero]
    exact tally_empty (d := (G.last-a)*i) (Nat.le_of_lt e.lt) fun x ax xb h =>
      asc ((copy_previous ax xb ay yb l ik).mp h).1

theorem Forest.copy_coordinate (f : G.Forest) (e : G.Edge r a G.last)
    (ay : a ≤ y) (yb : y < G.last) (l : place a G.last k y ≤ t) (j : Nat) :
    (G.copy a r t).depth j (place a G.last k y) =
      G.depth j y + k * G.increment a r j y := by
  have w := tally_window (G := G.copy a r t) (F := G) (j := j) (d := (G.last-a)*k)
    (y := place a G.last k y) (z := y) ay (fun x ax xy => copy_within ax xy yb l)
  have start := f.copy_runs e ay yb l j (Nat.le_refl k)
  unfold depth
  unfold place at start w ⊢
  omega

theorem copy_early_depth (ab : a < G.last) (ya : y < a) (yt : y ≤ t) :
    (G.copy a r t).depth j y = G.depth j y :=
  depth_eq fun _ => copy_prefix ab yt (Nat.lt_trans ya ab)

end FiniteCopy.Graph
