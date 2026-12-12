import PivotSuffix

/-! One extra row pays for the entire finite iteration hierarchy over
the previous clock. This proof is purely about the matrix rules. -/
namespace FiniteCopy
open Graph

def stages (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => f x
  | k+1, x => iterate (stages f k) (x+1) (x+1)

noncomputable def jump (h : Nat) := stages (clock h)

def Fan (G : Graph) (h p k : Nat) :=
  ∀ j, j < k → G.Edge h (p+1) (p+1+(j+1))

def Fans (G : Graph) (h p k n : Nat) :=
  G.last = p+(k+1)*n ∧ ∀ i, i < n → Fan G h (p+(k+1)*i) k

/-- A positive row-h fan with k+1 leaves can pay the kth level. -/
def Spend (h k : Nat) :=
  ∀ {G : Graph} {p H x D}, Meter G H x (D-x) → 0 < x → G.last = p+1+(k+1) →
    Fan G h p (k+1) → Meter (G.truncate p) H (jump h k x) (D-jump h k x)

variable {G : Graph} {h k p i j x H D t n : Nat} {f : Nat → Nat}

theorem stages_big (inc : ∀ x, x+1 ≤ f x) (k x : Nat) : x+1 ≤ stages f k x := by
  induction k generalizing x with
  | zero => exact inc _
  | succ k ih =>
    exact iterate_steps (f := stages f k) (fun y => Nat.le_trans (Nat.le_succ _) (ih y))
      (Nat.zero_le (x+1)) (x+1)

theorem jump_big (h k x : Nat) : x+1 ≤ jump h k x := stages_big (clock_big h) k x

theorem Fans.front (a : Fans G h p k (n+1)) :
    Fans (G.truncate (p+(k+1)*n)) h p k n := by
  refine ⟨rfl,?_⟩
  intro i l j lt
  have len := a.1
  rw [Nat.mul_succ] at len
  have q := truncate_initial G (by omega : p+(k+1)*n ≤ G.last)
  have up : p+(k+1)*i + 1 + (j+1) ≤ p+(k+1)*n := by
    have b := Nat.mul_le_mul_left (k+1) l
    rw [Nat.mul_succ] at b
    omega
  exact (q.agree _ _ _ up).mpr (a.2 i (by omega) j lt)

theorem Spend.many (c : Spend h k) (m : Meter G H x (D-x)) (pos : 0 < x)
    (a : Fans G h p (k+1) n) :
    Meter (G.truncate p) H (iterate (jump h k) x n) (D-iterate (jump h k) x n) := by
  induction n generalizing G x with
  | zero =>
    have l : G.last = p := by simpa using a.1
    exact m.change ((truncate_initial G (Nat.le_of_eq l.symm)).same l.symm)
  | succ n ih =>
    have len := a.1
    rw [Nat.mul_succ] at len
    have next := c m pos (by omega : G.last = (p+(k+1+1)*n)+1+(k+1))
      (a.2 n (Nat.lt_succ_self _))
    exact ih (G := G.truncate (p+(k+1+1)*n)) next
      (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (jump_big _ _ _)) a.front

def fanRequest (h p k x : Nat) : Action := ⟨p+1,h,x,p+(k+1)*(x+1)⟩

theorem Fan.request (a : Fan G h p (k+1)) (len : G.last = p+1+(k+1))
    (high : 0 < h) (pos : 0 < x) : (fanRequest h p k x).Valid G := by
  have hit := a k (Nat.lt_succ_self _)
  rw [←len] at hit
  refine ⟨high,hit,pos,?_,?_⟩
  · change G.last ≤ p+(k+1)*(x+1)
    have l : 0 < (k+1)*x := Nat.mul_pos (Nat.zero_lt_succ k) pos
    rw [Nat.mul_succ]
    omega
  change p+(k+1)*(x+1)+1 ≤ G.last + (G.last-(p+1))*x
  rw [Nat.mul_succ,show G.last-(p+1) = k+1 by omega]
  omega

theorem Fan.copies (a : Fan G h p (k+1)) (len : G.last = p+1+(k+1)) (x : Nat) :
    Fans ((fanRequest h p k x).result G) h p k (x+1) := by
  refine ⟨rfl,?_⟩
  intro i l j jk
  have d : G.last-(p+1) = k+1 := by omega
  have bound : place (p+1) G.last i (p+1+(j+1)) ≤ p+(k+1)*(x+1) := by
    have m := Nat.mul_le_mul_left (k+1) l
    rw [Nat.mul_succ] at m
    rw [place,d]
    omega
  have step := (copy_within (r := h) (Nat.le_refl (p+1)) (by omega : p+1 < p+1+(j+1))
    (by omega : p+1+(j+1) < G.last) bound).mpr (a j (by omega))
  rw [place,d,place,d,show p+1+(k+1)*i = p+(k+1)*i+1 by omega,
    show p+1+(j+1)+(k+1)*i = p+(k+1)*i+1+(j+1) by omega] at step
  exact step

theorem Fan.bottom (a : Fan G h p 1) (len : G.last = p+1+1) (f : G.Forest) :
    Tail (G.truncate p) (seed h) G := by
  refine ⟨truncate_initial _ (by omega),len,?_⟩
  intro j x y e
  obtain ⟨l,u,v⟩ := clique_edge.mp e
  have ex : x = 0 := by omega
  have ey : y = 1 := by omega
  subst x y
  exact f.down v (a 0 (Nat.zero_lt_succ _))

theorem spend (high : 0 < h) (k : Nat) : Spend h k := by
  induction k with
  | zero =>
    intro G p H x D m _ len a
    exact (a.bottom len m.forest).clock m
  | succ k ih =>
    intro G p H x D m pos len a
    have step := m.action (a.request len high pos) (Nat.le_refl _)
    rw [Nat.sub_sub] at step
    have stack := ih.many step (Nat.zero_lt_succ _) (a.copies len x)
    apply stack.change
    have l : p ≤ p+(k+1+1)*(x+1) := Nat.le_add_right _ _
    have ab : p+1 < G.last := by omega
    have old : p ≤ G.last := by omega
    have eq : (G.truncate p).Initial ((fanRequest h p (k+1) x).result G) :=
      ⟨l,fun j u v ve => ((truncate_initial G old).agree j u v ve).trans
        (copy_prefix ab (Nat.le_trans ve l) (Nat.lt_trans
           (Nat.lt_succ_of_le (show v ≤ p from ve)) ab)).symm⟩
    exact (Initial.mk (Nat.le_refl _) (fun j u v ve => (eq.agree j u v ve).trans
      ((truncate_initial ((fanRequest h p (k+1) x).result G) l).agree j u v ve).symm)
      : (G.truncate p).Initial (((fanRequest h p (k+1) x).result G).truncate p)).same rfl

theorem EmptyAt.clique_meter (d : EmptyAt (h+1) x t) (p : 0 < x) :
    Meter (clique h x) h (x+1) (x+t-(x+1)) := by
  have safe := d.safe.path (seed_path h p) (by rw [Fits];exact ⟨Nat.le_refl _,trivial⟩)
    (by simp)
  exact ⟨clique_forest _ _,clique_height _ _,safe.relax (Nat.le_refl _) (by omega)⟩

theorem jump_deadline (high : 0 < h) (d : EmptyAt (h+1) (k+2) t) :
    jump h k (k+2+1) < k+2+t := by
  have m := d.clique_meter (by omega)
  have a : Fan (clique h (k+2)) h 0 (k+1) :=
    fun j l => clique_edge.mpr ⟨by omega,by omega,Nat.le_refl _⟩
  have p := (spend high k m (Nat.zero_lt_succ _) (by dsimp [clique];omega) a).safe.pos
  omega

/-- No rescaling. On input k+2 the next clock exceeds the kth level of
the fast iteration hierarchy based at the old absolute clock. -/
theorem adjacent (high : 0 < h) (k : Nat) :
    jump h k (k+3) < clock (h+1) (k+2) :=
  jump_deadline high (duration_empty _ _)

end FiniteCopy
