import PivotRates

/-! Private one-color stars embedded in an arbitrary graph. Extra edges
can be ignored, since a specified edge has a budget-preserving route. -/
namespace FiniteCopy
open Graph

structure Meter (G : Graph) (h x t : Nat) : Prop where
  forest : G.Forest
  height : G.Height h
  safe : Safe G x t

def Star (G : Graph) (p k : Nat) :=
  ∀ j, j < k → G.Edge 1 (p+1) (p+1+(j+1))

def Stack (G : Graph) (p k n : Nat) :=
  G.last = p+(k+1)*n ∧ ∀ i, i < n → Star G (p+(k+1)*i) k

def Consume (k : Nat) :=
  ∀ {G : Graph} {p h x D}, Meter G h x (D-x) → 0 < x → G.last = p+1+k → Star G p k →
    Meter (G.truncate p) h (rate k x) (D-rate k x)

variable {G B : Graph} {h k n p i j x y t s : Nat} {A : Action}

theorem Meter.relax (m : Meter G h x t) (l : y ≤ x) (u : t ≤ s) :
    Meter G h y s := ⟨m.forest,m.height,m.safe.relax l u⟩

theorem Meter.action (m : Meter G h x t) (v : A.Valid G) (l : A.digit ≤ x) :
    Meter (A.result G) h (x+1) (t-1) :=
  ⟨v.forest m.forest,m.height.copy _ _ _,m.safe.action m.forest m.height v l⟩

theorem Meter.native (m : Meter G h x t) (step : G.Native i B) (l : i ≤ x) :
    Meter B h (x+1) (t-1) :=
  ⟨step.forest m.forest,step.height m.height,m.safe.digit step l⟩

theorem Meter.change (m : Meter G h x t) (same : B.Same G) : Meter B h x t := by
  refine ⟨same.initial.forest m.forest,same.initial.height m.height,?_⟩
  intro u F path fits
  by_cases e : u = []
  · rw [e]; exact m.safe.pos
  exact m.safe u F (path.start e same.symm) fits

theorem Stack.front (a : Stack G p k (n+1)) :
    Stack (G.truncate (p+(k+1)*n)) p k n := by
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

theorem Consume.stack (c : Consume k) (m : Meter G h x (t-x)) (pos : 0 < x)
    (a : Stack G p k n) :
    Meter (G.truncate p) h (iterate (rate k) x n) (t-iterate (rate k) x n) := by
  induction n generalizing G x with
  | zero =>
    have l : G.last = p := by simpa using a.1
    exact m.change ((truncate_initial G (Nat.le_of_eq l.symm)).same l.symm)
  | succ n ih =>
    have len := a.1
    rw [Nat.mul_succ] at len
    have next := c m pos (by omega : G.last = (p+(k+1)*n)+1+k)
      (a.2 n (Nat.lt_succ_self _))
    exact ih (G := G.truncate (p+(k+1)*n)) next
      (Nat.lt_of_lt_of_le pos (rate_above _ _)) a.front

def starRequest (p k x : Nat) : Action := ⟨p+1,1,x,p+(k+1)*(x+1)⟩

theorem Star.request (a : Star G p (k+1)) (len : G.last = p+1+(k+1)) (pos : 0 < x) :
    (starRequest p k x).Valid G := by
  have hit := a k (Nat.lt_succ_self _)
  rw [←len] at hit
  refine ⟨Nat.zero_lt_succ 0,hit,pos,?_,?_⟩
  · change G.last ≤ p+(k+1)*(x+1)
    have l : 0 < (k+1)*x := Nat.mul_pos (Nat.zero_lt_succ k) pos
    rw [Nat.mul_succ]
    omega
  change p+(k+1)*(x+1)+1 ≤ G.last + (G.last-(p+1))*x
  rw [Nat.mul_succ,show G.last-(p+1) = k+1 by omega]
  omega

theorem Star.copies (a : Star G p (k+1)) (len : G.last = p+1+(k+1)) (x : Nat) :
    Stack ((starRequest p k x).result G) p k (x+1) := by
  refine ⟨rfl,?_⟩
  intro i l j jk
  have d : G.last-(p+1) = k+1 := by omega
  have bound : place (p+1) G.last i (p+1+(j+1)) ≤ p+(k+1)*(x+1) := by
    have m := Nat.mul_le_mul_left (k+1) l
    rw [Nat.mul_succ] at m
    rw [place,d]
    omega
  have step := (copy_within (r := 1) (Nat.le_refl (p+1)) (by omega : p+1 < p+1+(j+1))
    (by omega : p+1+(j+1) < G.last) bound).mpr (a j (by omega))
  rw [place,d,place,d,show p+1+(k+1)*i = p+(k+1)*i+1 by omega,
    show p+1+(j+1)+(k+1)*i = p+(k+1)*i+1+(j+1) by omega] at step
  exact step

theorem consume (k : Nat) : Consume k := by
  induction k with
  | zero =>
    intro G p h x t m _ len _
    rw [rate,←Nat.sub_sub]
    exact m.native (.delete len.symm (truncate_initial _ (by omega))) (Nat.zero_le _)
  | succ k ih =>
    intro G p h x t m pos len a
    have step := m.action (a.request len pos) (Nat.le_refl _)
    rw [Nat.sub_sub] at step
    have stack := ih.stack step (Nat.zero_lt_succ _) (a.copies len x)
    apply stack.change
    have l : p ≤ p+(k+1)*(x+1) := Nat.le_add_right _ _
    have ab : p+1 < G.last := by omega
    have old : p ≤ G.last := by omega
    have eq : (G.truncate p).Initial ((starRequest p k x).result G) :=
      ⟨l,fun j u v ve => ((truncate_initial G old).agree j u v ve).trans
        (copy_prefix ab (Nat.le_trans ve l) (Nat.lt_trans
           (Nat.lt_succ_of_le (show v ≤ p from ve)) ab)).symm⟩
    exact (Initial.mk (Nat.le_refl _) (fun j u v ve => (eq.agree j u v ve).trans
      ((truncate_initial ((starRequest p k x).result G) l).agree j u v ve).symm)
      : (G.truncate p).Initial (((starRequest p k x).result G).truncate p)).same rfl

end FiniteCopy
