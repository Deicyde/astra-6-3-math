import PivotReach

/-! Counting incoming edges. The copy rule will give a literal coordinate
identity, including all nonascending entries. -/
namespace FiniteCopy.Graph
variable {G F : Graph} {j k x y z a b r t n m d : Nat}

theorem tally_eq (h : ∀ x, x < n → (G.Edge j x y ↔ F.Edge j x z)) :
    G.tally j y n = F.tally j z n :=
  Nat.le_antisymm (tally_mono fun i l => (h i l).mp) (tally_mono fun i l => (h i l).mpr)

theorem tally_stops (G : Graph) (j : Nat) (h : y ≤ n) : G.tally j y n = G.depth j y := by
  induction h with
  | refl => rfl
  | @step i le ih =>
    have no : ¬ G.Edge j i y := fun e => Nat.not_lt_of_ge le e.lt
    rw [tally,if_neg no,Nat.add_zero,ih]

theorem tally_pos : 0 < G.tally j y n ↔ ∃ x, x < n ∧ G.Edge j x y := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally]
    by_cases p : G.Edge j n y
    · rw [if_pos p]
      exact ⟨fun _ => ⟨n,Nat.lt_succ_self _,p⟩,fun _ => Nat.zero_lt_succ _⟩
    rw [if_neg p, Nat.add_zero, ih]
    constructor
    · rintro ⟨i,l,h⟩
      exact ⟨i,by omega,h⟩
    rintro ⟨i,l,h⟩
    have ne : i ≠ n := fun e => p (e ▸ h)
    exact ⟨i,by omega,h⟩

theorem depth_pos : 0 < G.depth j y ↔ ∃ x, G.Edge j x y := by
  rw [depth,tally_pos]
  exact ⟨fun ⟨x,_,e⟩ => ⟨x,e⟩,fun ⟨x,e⟩ => ⟨x,e.lt,e⟩⟩

theorem depth_zero (ht : G.Height k) (l : k < j) (y : Nat) : G.depth j y = 0 := by
  apply Classical.byContradiction
  intro h
  obtain ⟨_,p⟩ := depth_pos.mp (Nat.pos_of_ne_zero h)
  exact Nat.not_lt_of_ge (ht p) l

theorem Forest.order_depth (f : G.Forest) (le : y ≤ G.last) : G.depth 0 y = y := by
  suffices ∀ n, n ≤ y → G.tally 0 y n = n from this _ (Nat.le_refl _)
  intro n l
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally,if_pos (f.zero l le),ih (by omega)]

theorem Forest.lt_depth (f : G.Forest) (e : G.Edge j x y) : G.depth j x < G.depth j y := by
  rw [←tally_stops G j (Nat.le_of_lt e.lt)]
  exact tally_lt (fun _ _ t => f.trans t e) e.lt (fun p => Nat.lt_irrefl _ p.lt) e

theorem Forest.tally_early (f : G.Forest) (e : G.Edge j x y) :
    G.tally j y x = G.depth j x :=
  tally_eq (fun _ l => (f.chain e l).symm)

theorem tally_window (l : m ≤ n)
    (e : ∀ i, m ≤ i → i < n → (G.Edge j (i+d) y ↔ F.Edge j i z)) :
    G.tally j y (n+d) + F.tally j z m =
      G.tally j y (m+d) + F.tally j z n := by
  induction l with
  | refl => rfl
  | @step i mi ih =>
    have p := ih (fun x mx xi => e x mx (by omega))
    rw [Nat.succ_add,tally,tally]
    by_cases k : F.Edge j i z
    · rw [if_pos k, if_pos ((e i mi (by omega)).mpr k)]; omega
    rw [if_neg k, if_neg (fun t => k ((e i mi (by omega)).mp t))]
    omega

theorem tally_empty (l : m ≤ n)
    (e : ∀ i, m ≤ i → i < n → ¬ G.Edge j (i+d) y) :
    G.tally j y (n+d) = G.tally j y (m+d) := by
  induction l with
  | refl => rfl
  | @step i mi ih =>
    rw [Nat.succ_add,tally,if_neg (e i mi (by omega)),Nat.add_zero]
    exact ih (fun x mx xi => e x mx (by omega))

theorem place_end (ab : a < b) (i : Nat) :
    place a b (i+1) a = place a b i b := by rw [place,place,Nat.mul_succ]; omega

theorem place_increases (a b k : Nat) (xy : x < y) : place a b k x < place a b k y :=
  Nat.add_lt_add_right xy _

theorem place_earlier (_ax : a ≤ x) (xb : x < b) (ay : a ≤ y) (i : Nat) (l : i < k) :
    place a b i x < place a b k y := by
  have m := Nat.mul_le_mul_left (b-a) l
  rw [Nat.mul_succ] at m
  unfold place
  omega

end FiniteCopy.Graph
