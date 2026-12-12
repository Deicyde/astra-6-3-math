import PivotNative

/-! An executable compiler from arbitrary pivots to native digits. -/
namespace FiniteCopy.Graph

variable {G : Graph} {a b j r t v h n : Nat}

/-- Fuel counts remaining permitted resets, not calls or a proof of termination. -/
def prepare (h a r v t : Nat) : Nat → Graph → List Nat
  | 0, G => segment G.last a v t
  | n+1, G =>
    let k := G.highest h
    let p := G.parent k
    if p = a ∧ k = r then segment G.last a v t
    else segment G.last p 1 G.last ++ prepare h a r v t n (G.reset p k)

/-- Expose the prescribed pivot, take digit v and retain through t. -/
def route (G : Graph) (h a r v t : Nat) : List Nat :=
  prepare h a r v t (G.measure r (h+1-r)) G

theorem prepare_ne (h a r v t n : Nat) (G : Graph) : prepare h a r v t n G ≠ [] := by
  cases n with
  | zero => exact List.cons_ne_nil _ _
  | succ n =>
    rw [prepare]
    split <;> exact List.cons_ne_nil _ _

theorem route_ne (G : Graph) (h a r v t : Nat) : G.route h a r v t ≠ [] :=
  prepare_ne _ _ _ _ _ _ _

theorem Forest.prepare_path (f : G.Forest) (bound : G.Height h)
    (pos : 0 < r) (e : G.Edge r a G.last) (pv : 0 < v)
    (fits : t+1 ≤ G.last + (G.last-a)*v) (fuel : G.measure r (h+1-r) ≤ n) :
    G.Path (prepare h a r v t n G) (G.copy a r t) := by
  induction n generalizing G with
  | zero =>
    have l := bound e
    have red := f.measure_drop e (Nat.le_refl r) (show r < r + (h+1-r) by omega)
    omega
  | succ n ih =>
    let k := G.highest h
    let p := G.parent k
    have top : G.Top p k := selected_top bound pos e
    rw [prepare]
    split
    · next eq =>
      have target : G.Top a r := by
        obtain ⟨ex, ey⟩ := eq
        rw [← ex, ← ey]
        exact top
      exact target.segment_path pv fits
    next diff =>
      have rk := top.highest e
      have limit := bound top.edge
      have red : (G.reset p k).measure r (h+1-r) < G.measure r (h+1-r) :=
        f.measure_drop top.edge rk (by omega)
      have rest := ih (G := G.reset p k)
        (f.copy top.pos top.edge _) (bound.copy _ _ _) (f.survives e top diff)
        fits (by omega)
      exact top.reset_path.append
        (rest.congr_right (prepare_ne _ _ _ _ _ _ _) (f.reset_same top rk e.lt t).symm)

theorem Forest.route_path (f : G.Forest) (bound : G.Height h)
    (pos : 0 < r) (e : G.Edge r a G.last) (pv : 0 < v)
    (fits : t+1 ≤ G.last + (G.last-a)*v) :
    G.Path (G.route h a r v t) (G.copy a r t) :=
  f.prepare_path bound pos e pv fits (Nat.le_refl _)

theorem prepare_length (h a r v t n : Nat) (G : Graph) (ab : a < G.last) :
    (prepare h a r v t n G).length ≤
      (segment G.last a v t).length + G.last * n := by
  induction n generalizing G with
  | zero => rw [prepare, Nat.mul_zero, Nat.add_zero]; exact Nat.le_refl _
  | succ n ih =>
    rw [prepare]
    split
    · exact Nat.le_add_right _ _
    let k := G.highest h
    let p := G.parent k
    have rest : (prepare h a r v t n (G.reset p k)).length ≤
        (segment G.last a v t).length + G.last * n := ih _ ab
    have here : (segment G.last p 1 G.last).length ≤ G.last := by
      rw [segment, List.length_cons, List.length_replicate, Nat.mul_one]
      omega
    rw [List.length_append, Nat.mul_succ]
    change (segment G.last p 1 G.last).length + (prepare h a r v t n (G.reset p k)).length ≤ _
    omega

theorem route_length (G : Graph) (ab : a < G.last) (h r v t : Nat) :
    (G.route h a r v t).length ≤
      (segment G.last a v t).length + G.last * ((G.last+1)^(h+1-r)-1) := by
  apply Nat.le_trans (prepare_length _ _ _ _ _ _ _ ab)
  have lim := measure_lt G r (h+1-r)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

/-- The normalized two-column seed. -/
def seed (s : Nat) : Graph := clique s 1

theorem seed_top (h : Nat) : (seed (h+1)).Top 0 (h+1) where
  pos := Nat.zero_lt_succ _
  edge := clique_edge.mpr ⟨Nat.zero_lt_succ _, Nat.le_refl _, Nat.le_refl _⟩
  highest := fun _ _ e => clique_height _ _ e
  nearest := by
    intro x e
    have : x < 1 := e.lt
    omega

theorem seed_child (h b : Nat) :
    (clique h b).Same ((seed (h+1)).copy 0 (h+1) b) := by
  refine ⟨rfl, fun j x y => ?_⟩
  by_cases xy : x < y
  · have neq : ¬ Local 0 (seed (h+1)).last x y := by
      change ¬ Local 0 1 x y
      simp only [Local, block, Nat.sub_zero, Nat.div_one]
      omega
    rw [copy_cross neq, clique_edge]
    have hx : old 0 1 x = 0 := by
      have := old_lt (show 0 < 1 by omega) x
      omega
    have hy : old 0 1 y = 0 := by
      have := old_lt (show 0 < 1 by omega) y
      omega
    change _ ↔ x < y ∧ y ≤ b ∧ j < h+1 ∧ (clique (h+1) 1).Edge j (old 0 1 x) 1 ∧
      (clique (h+1) 1).Over j 0 (old 0 1 y)
    rw [hx, hy, clique_edge]
    exact ⟨fun l => ⟨xy, l.2.1, by omega, ⟨by omega, by omega, by omega⟩, Or.inl rfl⟩,
      fun l => ⟨xy, l.2.1, by omega⟩⟩
  exact ⟨fun l => (xy l.lt).elim, fun l => (xy l.lt).elim⟩

theorem seed_path (h : Nat) (pos : 0 < b) : (seed (h+1)).Path [b] (clique h b) := by
  refine .cons (.expand (seed_top h) pos ?_ (seed_child h b)) (.nil _)
  change b+1 = 1+(1-0)*b
  rw [Nat.sub_zero, Nat.one_mul, Nat.add_comm]

/-- A word generated by a finite list of native digits at a specified seed. -/
def GeneratedAt (G : Graph) (s : Nat) := ∃ u : List Nat, (seed s).Path u G

theorem GeneratedAt.step {B : Graph} {s : Nat} {u : List Nat}
    (a : G.GeneratedAt s) (t : G.Path u B) : B.GeneratedAt s := by
  obtain ⟨w, p⟩ := a
  exact ⟨_, p.append t⟩

theorem clique_below_seed (h b : Nat) : (clique h b).Below (seed (h+1)) := by
  let A := seed (h+1)
  have f : A.Forest := clique_forest _ _
  have e : A.Edge (h+1) 0 A.last := (seed_top h).edge
  by_cases pos : 1 ≤ b
  · have drop := f.copy_below_word e (t := b) pos
    obtain ⟨c, cle, pre, end'⟩ := drop
    have d : ∀ j y, (clique h b).depth j y = (A.copy 0 (h+1) b).depth j y :=
      fun _ _ => depth_eq (fun _ => (seed_child h b).edges _ _ _)
    refine ⟨c, cle, fun y l => ⟨(pre y l).1, fun j =>
      (d _ _).trans ((pre y l).2 j)⟩, ?_⟩
    rcases end' with fin|⟨cb, r, eq, lt⟩
    · exact Or.inl fin
    exact Or.inr ⟨cb, r, fun j l => (d _ _).trans (eq j l), by rwa [d]⟩
  refine ⟨1, Nat.le_refl _, ?_, Or.inl (show b < 1 by omega)⟩
  intro y l
  have ye : y = 0 := by omega
  subst y
  exact ⟨Nat.zero_le _, fun _ => rfl⟩

end FiniteCopy.Graph
