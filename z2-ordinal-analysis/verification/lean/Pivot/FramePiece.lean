import FramePanel
import FrameTerms

/-! The finite ordered graphs with places that interpret the place
calculus. The arity of a product is always that of its first factor.
At each place the color one link to the first vertex is mandatory. -/
namespace Frame

structure Piece (h : Nat) where
  body : Panel h
  n : Nat
  pin : Ink
  pos : 0 < body.size
  root : ∀ ⦃y⦄, 0 < y → y < body.size → body.E 0 0 y
  dom : ∀ ⦃j i y⦄, pin j i y → 0 < j ∧ j < h+2 ∧ i < n ∧ y < body.size
  first : ∀ ⦃i⦄, i < n → pin 1 i 0

def enabled (m j : Nat) := j = 1 ∨ (2 ≤ j ∧ m.testBit j = true)

theorem enabled_one (m : Nat) : enabled m 1 := .inl rfl

namespace Piece
variable {h j i x y : Nat} {X Y Z : Piece h} {p : Slot} {B : Panel h} {f : Ink}

theorem ext (b : X.body = Y.body) (n : X.n = Y.n)
    (k : ∀ j i y, 0 < j → j < h+2 → i < X.n → y < X.body.size →
      (X.pin j i y ↔ Y.pin j i y)) : X = Y := by
  have e : X.pin = Y.pin := by
    funext j i y
    apply propext
    constructor
    · intro a
      obtain ⟨p,l,m,d⟩ := X.dom a
      exact (k _ _ _ p l m d).mp a
    intro a
    obtain ⟨p,l,m,d⟩ := Y.dom a
    exact (k _ _ _ p l (n.symm ▸ m) (b.symm ▸ d)).mpr a
  cases X;cases Y;cases b;cases n;cases e;rfl

def link (n : Nat) (f : Ink) : Ink :=
  fun j x y => x = 0 ∧ (j = 0 ∨ f j n y)

def attach (X : Piece h) (B : Panel h) (f : Ink) : Piece h where
  body := X.body.join B (link X.n f)
  n := X.n
  pin := fun j i y => 0 < j ∧ j < h+2 ∧ i < X.n ∧ y < X.body.size+B.size ∧
    if y < X.body.size then X.pin j i y else f j i (y-X.body.size)
  pos := by rw [Panel.join_size];have := X.pos;omega
  root := by
    intro y lo hi
    rcases Panel.split y X.body.size with b|⟨y,rfl⟩
    · rw [Panel.left _ _ b];exact X.root lo b
    rw [Panel.join_size] at hi
    rw [Panel.across _ (by omega) X.pos (by omega)]
    exact ⟨rfl,.inl rfl⟩
  dom := fun {_ _ _} z => ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1⟩
  first := by
    intro i l
    have := X.pos
    exact ⟨by omega,by omega,l,by omega,by rw [if_pos X.pos];exact X.first l⟩

def pair (X Y : Piece h) := X.attach Y.body Y.pin
def push (X : Piece h) (B : Panel h) := X.attach B (fun _ _ _ => False)

theorem attach_left (B : Panel h) (f : Ink) (l : y < X.body.size) :
    (X.attach B f).pin j i y ↔ X.pin j i y := by
  constructor
  · intro e
    have m := e.2.2.2.2
    rw [if_pos l] at m
    exact m
  intro e
  obtain ⟨p,m,n,d⟩ := X.dom e
  exact ⟨p,m,n,by omega,by rw [if_pos l];exact e⟩

theorem attach_right (p : 0 < j) (l : j < h+2) (m : i < X.n) (b : y < B.size) :
    (X.attach B f).pin j i (X.body.size+y) ↔ f j i y := by
  change _ ∧ _ ∧ _ ∧ _ ∧ (if _ then _ else _) ↔ _
  simp only [p,l,m,show X.body.size+y < X.body.size+B.size by omega,
    true_and,if_neg (show ¬X.body.size+y<X.body.size by omega),Nat.add_sub_cancel_left]

theorem pair_left (Y : Piece h) (l : y < X.body.size) :
    (X.pair Y).pin j i y ↔ X.pin j i y := X.attach_left Y.body Y.pin l

theorem pair_right (Y : Piece h) (l : i < X.n) :
    (X.pair Y).pin j i (X.body.size+y) ↔ Y.pin j i y := by
  constructor
  · intro e
    obtain ⟨p,m,n,d⟩ := (X.pair Y).dom e
    change _ < X.body.size+Y.body.size at d
    exact (attach_right p m l (by omega)).mp e
  intro e
  obtain ⟨p,m,n,d⟩ := Y.dom e
  exact (attach_right p m l d).mpr e

theorem pair_body (X Y : Piece h) :
    (X.pair Y).body = X.body.join Y.body (link X.n Y.pin) := rfl

@[simp] theorem pair_n (X Y : Piece h) : (X.pair Y).n = X.n := rfl

@[simp] theorem pair_size (X Y : Piece h) :
    (X.pair Y).body.size = X.body.size+Y.body.size := rfl

theorem push_body (X : Piece h) (B : Panel h) :
    (X.push B).body = X.body.join B (fun j x _ => x = 0 ∧ j = 0) := by
  rw [show (fun j x (_ : Nat) => x = 0 ∧ j = 0) = link X.n (fun _ _ _ => False) by
    funext j x y;simp [link]]
  rfl

@[simp] theorem push_n (X : Piece h) (B : Panel h) : (X.push B).n = X.n := rfl

@[simp] theorem push_size (X : Piece h) (B : Panel h) :
    (X.push B).body.size = X.body.size+B.size := rfl

theorem push_pin (X : Piece h) (B : Panel h) (j i y : Nat) :
    (X.push B).pin j i y ↔ X.pin j i y := by
  rcases Panel.split y X.body.size with l|⟨y,rfl⟩
  · exact X.attach_left _ _ l
  constructor
  · intro e
    have m := e.2.2.2.2
    rw [if_neg (by omega)] at m;contradiction
  intro e
  have := (X.dom e).2.2.2;omega

theorem push_empty (X : Piece h) (m : B.size = 0) : X.push B = X := by
  refine ext (by rw [push_body,Panel.join_empty X.body m]) (push_n _ _) ?_
  exact fun _ _ _ _ _ _ _ => push_pin _ _ _ _ _

theorem pair_ground (X : Piece h) (m : Y.n = 0) : X.pair Y = X.push Y.body := by
  have z : Y.pin = fun _ _ _ => False := by
    funext j i y;apply propext
    exact ⟨fun e => by have := (Y.dom e).2.2.1;omega,False.elim⟩
  rw [pair,push,z]

end Piece
end Frame
