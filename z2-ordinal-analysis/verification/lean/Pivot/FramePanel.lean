import Init

/-! Ordered graphs, with h+2 physical colors and no ancestry
conditions. All predicates are false outside their finite support. -/
namespace Frame

abbrev Ink := Nat → Nat → Nat → Prop

structure Panel (h : Nat) where
  size : Nat
  E : Ink
  dom : ∀ ⦃j x y⦄, E j x y → j < h+2 ∧ x < y ∧ y < size

namespace Panel

variable {h j x y z n : Nat} {A B D : Panel h} {f g : Ink}

theorem ext (a : A.size = B.size)
    (k : ∀ j x y, j < h+2 → x < y → y < A.size → (A.E j x y ↔ B.E j x y)) :
    A = B := by
  have e : A.E = B.E := by
    funext j x y
    apply propext
    constructor
    · intro b
      obtain ⟨w,u,v⟩ := A.dom b
      exact (k _ _ _ w u v).mp b
    intro b
    obtain ⟨w,u,v⟩ := B.dom b
    exact (k _ _ _ w u (by omega)).mpr b
  cases A;cases B;cases a;cases e;rfl

def raw (h n : Nat) (e : Ink) : Panel h :=
  ⟨n,fun j x y => j < h+2 ∧ x < y ∧ y < n ∧ e j x y,
    fun {_ _ _} q => ⟨q.1,q.2.1,q.2.2.1⟩⟩

@[simp] theorem raw_size (h n : Nat) (f : Ink) : (raw h n f).size = n := rfl

theorem raw_in (l : j < h+2) (q : x < y) (b : y < n) :
    (raw h n f).E j x y ↔ f j x y := by
  exact ⟨fun m => m.2.2.2,fun m => ⟨l,q,b,m⟩⟩

def blank (h n : Nat) : Panel h := raw h n (fun _ _ _ => False)

def join (A B : Panel h) (f : Ink) : Panel h :=
  raw h (A.size+B.size) fun j x y =>
    if y < A.size then A.E j x y
    else if x < A.size then f j x (y-A.size)
    else B.E j (x-A.size) (y-A.size)

def sum (A B : Panel h) := A.join B (fun _ _ _ => False)

def cut (A : Panel h) (n : Nat) : Panel h := raw h n A.E

def drop (A : Panel h) := A.cut (A.size-1)

@[simp] theorem join_size (A B : Panel h) (f : Ink) :
    (A.join B f).size = A.size+B.size := rfl

@[simp] theorem sum_size (A B : Panel h) : (A.sum B).size = A.size+B.size := rfl

@[simp] theorem cut_size (A : Panel h) (n : Nat) : (A.cut n).size = n := rfl

@[simp] theorem drop_size (A : Panel h) : A.drop.size = A.size-1 := rfl

theorem left (B : Panel h) (f : Ink) (b : y < A.size) :
    (A.join B f).E j x y ↔ A.E j x y := by
  constructor
  · intro e
    obtain ⟨l,q,m⟩ := (A.join B f).dom e
    change (raw _ _ _).E _ _ _ at e
    rw [join_size] at m
    rw [raw_in l q m,if_pos b] at e
    exact e
  intro e
  obtain ⟨l,q,m⟩ := A.dom e
  rw [join,raw_in l q (by omega),if_pos b]
  exact e

theorem right (A B : Panel h) (f : Ink) (j x y : Nat) :
    (A.join B f).E j (A.size+x) (A.size+y) ↔ B.E j x y := by
  have ly : ¬A.size+y < A.size := by omega
  have lx : ¬A.size+x < A.size := by omega
  constructor
  · intro e
    obtain ⟨l,q,m⟩ := (A.join B f).dom e
    rw [join_size] at m
    rw [join,raw_in l q m,if_neg ly,if_neg lx,
      Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at e
    exact e
  intro e
  obtain ⟨l,q,m⟩ := B.dom e
  rw [join,raw_in l (by omega) (by omega),if_neg ly,if_neg lx,
    Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  exact e

theorem across (f : Ink) (l : j < h+2) (p : x < A.size) (q : y < B.size) :
    (A.join B f).E j x (A.size+y) ↔ f j x y := by
  rw [join,raw_in l (by omega) (by omega),if_neg (by omega),if_pos p,Nat.add_sub_cancel_left]

theorem cut_in (m : y < n) : (A.cut n).E j x y ↔ A.E j x y := by
  constructor
  · exact fun e => e.2.2.2
  intro e
  obtain ⟨l,q,_⟩ := A.dom e
  exact ⟨l,q,m,e⟩

theorem drop_in (m : y < A.size-1) : A.drop.E j x y ↔ A.E j x y := cut_in m

theorem zero (l : A.size = 0) (m : B.size = 0) : A = B := by
  apply ext (by omega)
  intros;omega

theorem join_empty (A : Panel h) (m : B.size = 0) (f : Ink) : A.join B f = A := by
  apply ext (by simp [m])
  intro j x y _ _ z
  rw [join_size] at z
  exact left _ _ (by omega)

theorem empty_join (B : Panel h) (m : A.size = 0) (f : Ink) : A.join B f = B := by
  apply ext (by simp [m])
  intro j x y _ _ _
  simpa only [m,Nat.zero_add] using right A B f j x y

theorem split (y n : Nat) : y < n ∨ ∃ k, y = n+k := by
  by_cases l : y < n
  · exact .inl l
  exact .inr ⟨y-n,by omega⟩

theorem join_ext (l : D.size = A.size+B.size)
    (a : ∀ j x y, y < A.size → (D.E j x y ↔ A.E j x y))
    (b : ∀ j x y, y < B.size → (D.E j (A.size+x) (A.size+y) ↔ B.E j x y))
    (c : ∀ j x y, j < h+2 → x < A.size → y < B.size →
      (D.E j x (A.size+y) ↔ f j x y)) : D = A.join B f := by
  apply ext l
  intro j x y k _ m
  rcases split y A.size with hy|⟨y,rfl⟩
  · rw [left _ _ hy,a _ _ _ hy]
  rcases split x A.size with hx|⟨x,rfl⟩
  · rw [across _ k hx (by omega),c _ _ _ k hx (by omega)]
  rw [right,b _ _ _ (by omega)]

end Panel
end Frame
