import PivotWidth

/-!
Prefix-preserving consumption for a clique followed by a row-one fan.
We include the empty prefix. This avoids losing one vertex in the width bound.
-/
namespace FiniteCopy.Width
open Graph

structure Block (G : Graph) (h b k p : Nat) : Prop where
  keep : ∀ ⦃j u v⦄, (clique h b).Edge j u v → G.Edge j (p+u) (p+v)
  leaves : ∀ i, i < k → G.Edge 1 p (p+b+(i+1))

/-- n+1 consecutive blocks, each of width b+k+1. -/
structure Stack (G : Graph) (h b k p n : Nat) : Prop where
  size : G.last = p+(b+k+1)*n+(b+k)
  all : ∀ i, i ≤ n → Block G h b k (p+(b+k+1)*i)

/-- A prefix of length p remains. When it is empty only the time inequality remains. -/
def Released (G : Graph) (h p y D : Nat) :=
  y ≤ D ∧ ∀ q, p = q+1 → Meter (G.truncate q) h y (D-y)

noncomputable def cost (h b k : Nat) := stages (widthClock h b) k

def Pay (h b k : Nat) :=
  ∀ {G : Graph} {p x D}, Meter G h x (D-x) → 0 < x → G.last = p+(b+k) →
    Block G h b k p → Released G h p (cost h b k x) D

variable {G A : Graph} {h b k x y p q j u v i n D : Nat}

theorem cost_pos (h b k x : Nat) : 0 < cost h b k x :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (stages_big (widthGrowing h b).big k x)

theorem Released.transfer (r : Released A h p y D)
    (agree : ∀ q, p = q+1 → (G.truncate q).Same (A.truncate q)) : Released G h p y D :=
  ⟨r.1,fun q e => (r.2 q e).change (agree q e)⟩

theorem Stack.front (s : Stack G h b k p (n+1)) :
    Stack (G.truncate (p+(b+k+1)*n+(b+k))) h b k p n := by
  refine ⟨rfl,?_⟩
  intro i l
  have size := s.size
  rw [Nat.mul_succ] at size
  have pre := truncate_initial G (by omega : p+(b+k+1)*n+(b+k) ≤ G.last)
  have le := Nat.mul_le_mul_left (b+k+1) l
  have blk := s.all i (Nat.le_succ_of_le l)
  constructor
  · intro j u v e
    have ev := (clique_edge.mp e).2.1
    exact (pre.agree _ _ _ (by change _ ≤ p+(b+k+1)*n+(b+k);omega)).mpr (blk.keep e)
  intro a lt
  exact (pre.agree _ _ _ (by change _ ≤ p+(b+k+1)*n+(b+k);omega)).mpr (blk.leaves a lt)

theorem Pay.many (pay : Pay h b k) (m : Meter G h x (D-x)) (pos : 0 < x)
    (s : Stack G h b k p n) : Released G h p (iterate (cost h b k) x (n+1)) D := by
  induction n generalizing G x with
  | zero =>
    have w := s.all 0 (Nat.le_refl _)
    simp only [Nat.mul_zero,Nat.add_zero] at w
    exact pay m pos (by simpa using s.size) w
  | succ n ih =>
    have r := pay m pos s.size (s.all _ (Nat.le_refl _))
    have prev := r.2 (p+(b+k+1)*n+(b+k)) (by rw [Nat.mul_succ];omega)
    have done := ih prev (cost_pos ..) s.front
    refine done.transfer ?_
    intro q eq
    have z := s.size
    rw [Nat.mul_succ] at z
    have pre := truncate_initial G (by omega : p+(b+k+1)*n+(b+k) ≤ G.last)
    have a := truncate_initial G (by omega : q ≤ G.last)
    have f := truncate_initial (G.truncate (p+(b+k+1)*n+(b+k)))
      (by change q ≤ p+(b+k+1)*n+(b+k);omega : q ≤ _)
    exact (Initial.mk (Nat.le_refl q) (fun j u v l =>
      (a.agree j u v l).trans (((f.trans pre).agree j u v l).symm))
      : (G.truncate q).Initial ((G.truncate (p+(b+k+1)*n+(b+k))).truncate q)).same rfl

theorem pay_zero (h b : Nat) : Pay h b 0 := by
  intro G p x D m _ len block
  cases p with
  | zero =>
    have l : G.last = b := by omega
    have same : (clique h b).Same G := by
      refine ⟨l.symm,?_⟩
      intro j u v
      constructor
      · intro e
        simpa only [Nat.zero_add] using block.keep e
      intro e
      exact clique_edge.mpr ⟨e.lt,Nat.le_trans e.le_last (Nat.le_of_eq l),m.height e⟩
    have bound := widthMin (widthSafe.mp (m.change same).safe)
    have pos := m.safe.pos
    refine ⟨?_,by intros;omega⟩
    change x + widthTime h b x ≤ D
    omega
  | succ q =>
    have tail : Tail (G.truncate q) (clique h b) G :=
      ⟨truncate_initial G (by omega), by change G.last = q+1+b;omega, block.keep⟩
    have t := tail.width m
    have l := t.safe.pos
    refine ⟨?_,?_⟩
    · change widthClock h b x ≤ D
      omega
    intro j e
    rw [show j = q by omega]
    exact t

end FiniteCopy.Width
