import FramePiece

namespace Frame.Piece

variable {h j i x y a : Nat} {X Y Z : Piece h} {s p : Slot} {B : Panel h}

/-- Read a slot, with a virtual final slot for the cone of the root. -/
def source (X : Piece h) (j i y : Nat) :=
  if i = X.n then (y = 0 ∨ X.body.E j 0 y) else X.pin j i y

theorem source_first (X : Piece h) (a : i ≤ X.n) : X.source 1 i 0 := by
  rw [source]
  split
  · exact .inl rfl
  exact X.first (by omega)

def plantAt (s : Slot) (X : Piece h) (a : s.pos ≤ X.n) : Piece h where
  body := X.body
  n := X.n + 1
  pin := fun j i y => 0 < j ∧ j < h+2 ∧ i < X.n+1 ∧ y < X.body.size ∧
    if i < s.pos then X.pin j i y
    else if i = s.pos then enabled s.mask j ∧ X.source j s.pos y
    else X.pin j (i-1) y
  pos := X.pos
  root := X.root
  dom := fun {_ _ _} z => ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1⟩
  first := by
    intro i l
    refine ⟨by omega,by omega,l,X.pos,?_⟩
    split
    · exact X.first (by omega)
    split
    · exact ⟨enabled_one _,X.source_first a⟩
    exact X.first (by omega)

def plant (s : Slot) (X : Piece h) :=
  if p : s.pos ≤ X.n then plantAt s X p else X

@[simp] theorem plant_body (p : Slot) (X : Piece h) : (plant p X).body = X.body := by
  rw [plant];split <;> rfl

theorem plant_n (a : p.pos ≤ X.n) : (plant p X).n = X.n+1 := by
  rw [plant,dif_pos a];rfl

theorem plant_before (a : p.pos ≤ X.n) (b : i < p.pos) :
    (plant p X).pin j i y ↔ X.pin j i y := by
  rw [plant,dif_pos a]
  constructor
  · intro e
    have t := e.2.2.2.2
    rw [if_pos b] at t
    exact t
  intro e
  obtain ⟨l,m,n,d⟩ := X.dom e
  exact ⟨l,m,by omega,d,by rw [if_pos b];exact e⟩

theorem plant_after (a : p.pos ≤ X.n) (b : p.pos ≤ i) :
    (plant p X).pin j (i+1) y ↔ X.pin j i y := by
  rw [plant,dif_pos a]
  constructor
  · intro e
    have t := e.2.2.2.2
    rw [if_neg (by omega),if_neg (by omega)] at t
    exact t
  intro e
  obtain ⟨l,m,n,d⟩ := X.dom e
  exact ⟨l,m,by omega,d,by rw [if_neg (by omega),if_neg (by omega)];exact e⟩

theorem plant_at (a : p.pos ≤ X.n) (l : 0 < j) (m : j < h+2) (d : y < X.body.size) :
    (plant p X).pin j p.pos y ↔ enabled p.mask j ∧ X.source j p.pos y := by
  rw [plant,dif_pos a]
  constructor
  · intro e
    have t := e.2.2.2.2
    rw [if_neg (by omega),if_pos rfl] at t
    exact t
  exact fun e => ⟨l,m,by omega,d,by rw [if_neg (by omega),if_pos rfl];exact e⟩

theorem source_before (a : p.pos ≤ X.n) (b : i < p.pos) :
    (plant p X).source j i y ↔ X.source j i y := by
  rw [source,plant_n a,if_neg (by omega),source,if_neg (by omega),plant_before a b]

theorem source_after (a : p.pos ≤ X.n) (b : p.pos ≤ i) :
    (plant p X).source j (i+1) y ↔ X.source j i y := by
  simp only [source,plant_n a,plant_body,Nat.succ.injEq,plant_after a b]

theorem plant_switch (u : s.pos < p.pos) (v : p.pos ≤ X.n) :
    plant s (plant p X) = plant (p.raise 1) (plant s X) := by
  have v' : s.pos ≤ X.n := by omega
  have s1 : s.pos ≤ (plant p X).n := by rw [plant_n v];omega
  have p1 : (p.raise 1).pos ≤ (plant s X).n := by rw [plant_n v',Slot.up];omega
  refine ext (by simp) (by rw [plant_n s1,plant_n p1,plant_n v,plant_n v']) ?_
  intro j i y l m _ d
  rw [plant_body,plant_body] at d
  rcases Nat.lt_trichotomy i s.pos with b|rfl|b
  · rw [plant_before s1 b,plant_before p1 (by rw [Slot.up];omega),
      plant_before v (by omega),plant_before v' b]
  · rw [plant_at s1 l m (by rw [plant_body];exact d),source_before v u,
      plant_before p1 (by rw [Slot.up];omega),plant_at v' l m d]
  cases i with
  | zero => omega
  | succ i =>
    have i1 : s.pos ≤ i := by omega
    rw [plant_after s1 i1]
    rcases Nat.lt_trichotomy i p.pos with b|rfl|b
    · rw [plant_before v b,plant_before p1 (by rw [Slot.up];omega),plant_after v' i1]
    · rw [plant_at v l m d]
      change _ ↔ (plant (p.raise 1) (plant s X)).pin _ (p.raise 1).pos _
      rw [plant_at p1 l m (by rw [plant_body];exact d),Slot.up,source_after v' i1]
      rfl
    cases i with
    | zero => omega
    | succ i =>
      rw [plant_after v (by omega),plant_after p1 (by rw [Slot.up];omega),
        plant_after v' (by omega)]

end Frame.Piece
