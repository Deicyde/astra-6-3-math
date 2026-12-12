import PivotRoute

/-! Reconstructing vacant room at a saved closure directly from its graph.
A record is never consumed by using one of its ancestors as a pivot. -/
namespace FiniteCopy.Graph

variable {A B G : Graph} {h x y z a b r j t d k l m n : Nat}

/-- There are at least d earlier vertices in the row h ancestry of y. -/
def Room (G : Graph) (h y : Nat) : Nat → Prop
  | 0 => True
  | d+1 => ∃ x, G.Edge h x y ∧ G.Room h x d

theorem Room.zero (G : Graph) (h y : Nat) : G.Room h y 0 := trivial

theorem Room.succ_iff : G.Room h y (d+1) ↔ ∃ x, G.Edge h x y ∧ G.Room h x d := Iff.rfl

theorem Room.map {σ : Nat → Nat} (r : A.Room h y d)
    (pres : ∀ i j, j ≤ y → A.Edge h i j → B.Edge h (σ i) (σ j)) :
    B.Room h (σ y) d := by
  induction d generalizing y with
  | zero => exact Room.zero _ _ _
  | succ d ih =>
    obtain ⟨x, xy, rx⟩ := succ_iff.mp r
    exact succ_iff.mpr ⟨σ x, pres _ _ (Nat.le_refl _) xy,
      ih rx (fun i j le => pres i j (Nat.le_trans le (Nat.le_of_lt xy.lt)))⟩

theorem Room.retarget (r : A.Room h y d)
    (earlier : ∀ i j, j < y → A.Edge h i j → B.Edge h i j)
    (into : ∀ i, A.Edge h i y → B.Edge h i z) : B.Room h z d := by
  cases d with
  | zero => exact Room.zero _ _ _
  | succ d =>
    obtain ⟨x, xy, rx⟩ := succ_iff.mp r
    exact succ_iff.mpr ⟨x, into x xy, rx.map (σ := id)
      (fun i j le => earlier i j (Nat.lt_of_le_of_lt le xy.lt))⟩

theorem Room.later (r : G.Room h x d) (f : G.Forest) (xy : G.Edge h x y) :
    G.Room h y d :=
  r.retarget (fun _ _ _ v => v) (fun _ v => f.trans v xy)

theorem Room.reduce (r : G.Room h y n) (le : m ≤ n) : G.Room h y m := by
  induction n generalizing m y with
  | zero =>
    have e : m = 0 := by omega
    rw [e]
    exact Room.zero _ _ _
  | succ n ih =>
    obtain ⟨x, xy, rx⟩ := succ_iff.mp r
    cases m with
    | zero => exact Room.zero _ _ _
    | succ m => exact succ_iff.mpr ⟨x, xy, ih rx (by omega)⟩

theorem Room.at_parent (r : G.Room h G.last (d+1)) (f : G.Forest) :
    G.Edge h (G.parent h) G.last ∧ G.Room h (G.parent h) d := by
  obtain ⟨x, edge, rx⟩ := succ_iff.mp r
  obtain ⟨top, le⟩ := parent_spec edge
  refine ⟨top, ?_⟩
  rcases Nat.eq_or_lt_of_le le with eq|lt
  · rwa [←eq]
  exact rx.later f ((f.chain top lt).mpr edge)

theorem clique_room (h b : Nat) : (clique h b).Room h b b := by
  suffices aux : ∀ y, y ≤ b → (clique h b).Room h y y from aux b (Nat.le_refl _)
  intro y
  induction y with
  | zero => exact fun _ => Room.zero _ _ _
  | succ y ih =>
    intro yb
    exact Room.succ_iff.mpr ⟨y, clique_edge.mpr ⟨by omega, yb, Nat.le_refl _⟩, ih (by omega)⟩

theorem Room.saved (room : G.Room h a d) (ab : a < G.last) (i : Nat)
    (ht : head a G.last i ≤ t) :
    (G.copy a r t).Room h (head a G.last i) d := by
  refine room.retarget ?_ (fun _ p => copy_saved ab ht p)
  intro x y ya xy
  have lt := Nat.lt_trans ya ab
  have le := Nat.le_trans (head_le _ _ _) ht
  exact (copy_prefix ab (Nat.le_trans (Nat.le_of_lt lt) le) lt).mpr xy

theorem Room.invoked (room : G.Room h a d) (ab : a < G.last) (r : Nat) :
    (G.copy a r G.last).Room h G.last d := by
  have ht : head a G.last 0 ≤ G.last := by rw [head_zero]; exact Nat.le_refl _
  simpa only [head_zero] using room.saved (r := r) ab 0 ht

theorem Room.allocated (room : G.Room h G.last (d+1)) (f : G.Forest) (il : k ≤ l) :
    (G.copy (G.parent h) h (head (G.parent h) G.last l)).Room h
      (head (G.parent h) G.last k) d :=
  (room.at_parent f).2.saved (room.at_parent f).1.lt _ (head_mono _ _ il)

theorem Room.shifted (room : G.Room h x d) (ab : a < G.last) (xb : x < G.last)
    (xt : shift a G.last x ≤ t) : (G.copy a r t).Room h (shift a G.last x) d :=
  room.map (σ := shift a G.last) fun _ j jx e =>
    copy_shift ab (Nat.lt_of_le_of_lt jx xb)
      (Nat.le_trans (by
        rcases Nat.eq_or_lt_of_le jx with eq|lt
        · rw [eq]; exact Nat.le_refl _
        exact Nat.le_of_lt (shift_lt _ _ lt)) xt) e

end FiniteCopy.Graph
