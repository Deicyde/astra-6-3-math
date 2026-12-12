import FrameInterface
import FramePins

/-! A family of literal copies with specified crossings. Its first
copy can be added in front of a complete family of later copies. -/
namespace Frame.Piece
open Panel

abbrev ix (d i x : Nat) := d*i+x

structure Series (X Y : Piece h) (f : Ink) (q : Nat) : Prop where
  n : Y.n = X.n
  size : Y.body.size = X.body.size*(q+1)
  pins : ∀ j t i y, i ≤ q → y < X.body.size →
    (Y.pin j t (ix X.body.size i y) ↔ X.pin j t y)
  inside : ∀ j i x y, j < h+2 → i ≤ q → x < y → y < X.body.size →
    (Y.body.E j (ix X.body.size i x) (ix X.body.size i y) ↔ X.body.E j x y)
  cross : ∀ j i k x y, j < h+2 → i < k → k ≤ q → x < X.body.size → y < X.body.size →
    (Y.body.E j (ix X.body.size i x) (ix X.body.size k y) ↔ f j x y)

variable {h a q s d i x : Nat} {X Y Z V T : Piece h} {f g u : Ink}

theorem ix_zero (d x : Nat) : ix d 0 x = x := by simp [ix]

theorem ix_succ (d i x : Nat) : ix d (i+1) x = d+ix d i x := by
  rw [ix,Nat.mul_succ,ix];omega

theorem ix_hi (m : i ≤ q) (b : x < d) : ix d i x < d*(q+1) := by
  have := Nat.mul_le_mul_left d m
  rw [ix,Nat.mul_succ];omega

theorem series_zero (X : Piece h) (f : Ink) : Series X X f 0 := by
  refine ⟨rfl,by rw [Nat.mul_one],?_,?_,?_⟩
  · intro j t i y _ _
    rw [show i=0 by omega,ix_zero]
  · intro j i x y _ _ _ _
    rw [show i=0 by omega,ix_zero,ix_zero]
  intros;omega

theorem Series.prepend (t : Series Z V f q) (e : Seam X Y V g)
    (m : Z.body = X.body)
    (early : ∀ j i y, i < X.n → y < X.body.size → (Z.pin j i y ↔ X.pin j i y))
    (links : ∀ j x k y, j < h+2 → x < X.body.size → k ≤ q → y < X.body.size →
      (g j x (ix X.body.size k y) ↔ f j x y)) :
    Series X Y f (q+1) := by
  have big := t.size
  rw [m] at big
  refine ⟨e.n,by rw [e.size,big,Nat.mul_succ _ (q+1),Nat.add_comm],?_,?_,?_⟩
  · intro j u i y a b
    cases i with
    | zero => rw [ix_zero,e.left _ _ _ b]
    | succ i =>
      rw [ix_succ]
      by_cases l : u < X.n
      · have r := t.pins j u i y (by omega) (by rw [m];exact b)
        rw [m] at r
        rw [e.right _ _ _ l,r,early _ _ _ l b]
      exact iff_of_false (no_pin (by rw [e.n];omega)) (no_pin (by omega))
  · intro j i x y a b l u
    cases i with
    | zero => rw [ix_zero,ix_zero,e.first u]
    | succ i =>
      have r := t.inside j i x y a (by omega) l (by rw [m];exact u)
      rw [m] at r
      rw [ix_succ,ix_succ,e.final,r]
  intro j i k x y a b c d z
  cases k with
  | zero => omega
  | succ k =>
    rw [ix_succ _ k y]
    cases i with
    | zero =>
      have u := ix_hi (show k ≤ q by omega) z
      rw [ix_zero,e.cross a d (by omega),links _ _ _ _ a d (by omega) z]
    | succ i =>
      have r := t.cross j i k x y a (by omega) (by omega) (by rw [m];exact d) (by rw [m];exact z)
      rw [m] at r
      rw [ix_succ,e.final,r]

theorem Series.echo (t : Series X Y f q) (e : Seam X Z T u) (b : T.body.size = 1)
    (c : ∀ j x y, j < h+2 → x < X.body.size → y < X.body.size →
      (f j x y ↔ j < s ∧ u j x 0 ∧ (y = 0 ∨ X.body.E j 0 y))) :
    Z.Echo Y 0 X.body.size s q := by
  refine ⟨⟨X.pos,by rw [e.size,b,Nat.zero_add],by rw [t.size,Nat.zero_add],
    by intros;omega,by intros;omega,?_,?_⟩,
    t.n.trans e.n.symm,by intros;omega,?_⟩
  · intro j i x y l k m n
    rw [loc,loc,Nat.zero_add,Nat.zero_add,Nat.zero_add,Nat.zero_add,e.first n]
    exact t.inside _ _ _ _ l k m n
  · intro j i k x y l a h1 d v
    have r := e.cross (j:=j) (x:=x) (y:=0) l d (by omega)
    rw [Nat.add_zero] at r
    simp only [loc,Nat.zero_add,r,e.first v]
    exact (t.cross _ _ _ _ _ l a h1 d v).trans (c _ _ _ l d v)
  intro j i k y a v
  simp only [loc,Nat.zero_add,e.left _ _ _ v]
  exact t.pins _ _ _ _ a v

end Frame.Piece
