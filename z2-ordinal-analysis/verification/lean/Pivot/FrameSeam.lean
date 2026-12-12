import FramePlaces

/-! The interface at the end of a nonempty list. Its old external
places can still reach a new suffix. Only specified internal vertices
of the list can also reach it. -/
namespace Frame.Piece
open Panel

def port (X : Piece h) (R : Nat → Prop) (Z : Piece h) : Ink :=
  fun j x y => (j = 0 ∧ R x) ∨ (x = 0 ∧ Z.pin j X.n y)

def connect (X : Piece h) (R : Nat → Prop) (Z : Piece h) (f : Ink) : Ink :=
  fun j x y => if x < X.body.size then X.port R Z j x y else f j (x-X.body.size) y

structure Seam (X Y Z : Piece h) (f : Ink) : Prop where
  n : Y.n = X.n
  body : Y.body = X.body.join Z.body f
  left : ∀ j i y, y < X.body.size → (Y.pin j i y ↔ X.pin j i y)
  right : ∀ j i y, i < X.n → (Y.pin j i (X.body.size+y) ↔ Z.pin j i y)

abbrev Shell (X Y Z : Piece h) (R : Nat → Prop) := Seam X Y Z (X.port R Z)

variable {h j i x y : Nat} {X Y Z U V W A B : Piece h} {f g : Ink} {R : Nat → Prop}

theorem shell_pair (U V : Piece h) : Shell U (U.pair V) V (fun x => x=0) := by
  refine ⟨rfl,?_,fun _ _ _ a => pair_left _ a,fun _ _ _ a => pair_right _ a⟩
  have l : link U.n V.pin = U.port (fun x => x=0) V := by
    funext j x y
    unfold port link
    apply propext;grind
  rw [pair_body,l]

namespace Seam

theorem size (g : Seam X Y Z f) : Y.body.size = X.body.size + Z.body.size := by
  rw [g.body,join_size]

theorem change (e : Seam X Y Z f) (l : f = g) : Seam X Y Z g := l ▸ e

theorem first (e : Seam X Y Z f) (k : y < X.body.size) :
    Y.body.E j x y ↔ X.body.E j x y := by rw [e.body,Panel.left _ _ k]

theorem final (e : Seam X Y Z f) (j x y : Nat) :
    Y.body.E j (X.body.size+x) (X.body.size+y) ↔ Z.body.E j x y := by
  rw [e.body,Panel.right]

theorem cross (e : Seam X Y Z f) (l : j < h+2) (a : x < X.body.size) (b : y < Z.body.size) :
    Y.body.E j x (X.body.size+y) ↔ f j x y := by rw [e.body,Panel.across _ l a b]

theorem relay (e : Seam X Y Z f) (l : i < X.n ∨ Z.n ≤ X.n) :
    Y.pin j i (X.body.size+y) ↔ Z.pin j i y := by
  by_cases p : i < X.n
  · exact e.right _ _ _ p
  exact iff_of_false (no_pin (by rw [e.n];omega)) (no_pin (by omega))

/-- Compose at a graft site. Either the old initial arity is smaller
than the middle arity or the final terms use only middle places. -/
theorem bind (e : Seam V W Z f) (l : Shell U A V R) (m : Shell U B W R)
    (k : U.n < V.n ∨ Z.n ≤ V.n) : Seam A B Z (U.connect R Z f) := by
  have a := l.size
  have b := m.size
  have c := e.size
  refine ⟨m.n.trans l.n.symm,?_,?_,?_⟩
  · apply Panel.join_ext (by omega)
    · intro j x y v
      by_cases cond : j < h+2 ∧ x < y
      case neg =>
        exact iff_of_false (fun u => by have := B.body.dom u;omega)
          (fun u => by have := A.body.dom u;omega)
      rcases Panel.split y U.body.size with t|⟨y,rfl⟩
      · rw [m.first t,l.first t]
      have yv : y < V.body.size := by omega
      rcases Panel.split x U.body.size with w|⟨x,rfl⟩
      · rw [m.cross cond.1 w (by omega),l.cross cond.1 w yv,port,port,e.left _ _ _ yv]
      rw [m.final,l.final,e.first yv]
    · intro j x y _
      rw [a,Nat.add_assoc,Nat.add_assoc,m.final,e.final]
    intro j x y k' d g
    rw [a,Nat.add_assoc,connect]
    rcases Panel.split x U.body.size with w|⟨x,rfl⟩
    · rw [if_pos w,m.cross k' w (by omega),port,port,e.relay k]
    rw [if_neg (by omega),m.final,e.cross k' (by omega) g,Nat.add_sub_cancel_left]
  · intro j i y v
    rcases Panel.split y U.body.size with t|⟨y,rfl⟩
    · rw [m.left _ _ _ t,l.left _ _ _ t]
    by_cases t : i < U.n
    · rw [m.right _ _ _ t,l.right _ _ _ t,e.left _ _ _ (by omega)]
    exact iff_of_false (no_pin (by rw [m.n];omega)) (no_pin (by rw [l.n];omega))
  intro j i y t
  rw [l.n] at t
  rw [a,Nat.add_assoc,m.right _ _ _ t,e.relay (by omega)]

end Seam
end Frame.Piece
