import FrameSeries

namespace Frame
open Places Piece Panel

abbrev Masks := Nat → Nat

def Masks.tail (J : Masks) : Masks := fun i => J (i+1)

/-- Insert the new places in order, at the current end of the places
of the block as a whole. -/
def cascade : Nat → Nat → Masks → Route
  | _, 0, _ => []
  | a, n+1, J => ⟨a,J 0⟩::cascade (a+1) n (Masks.tail J)

@[simp] theorem cascade_len (a n : Nat) (J : Masks) : (cascade a n J).length = n := by
  induction n generalizing a J <;> simp_all [cascade]

theorem cascade_fits (a n : Nat) (J : Masks) : Fits a (cascade a n J) := by
  induction n generalizing a J with
  | zero => trivial
  | succ n ih => exact ⟨Nat.le_refl _,ih _ _⟩

variable {h j i y a n q : Nat} {X Y Z : Piece h} {P : Spine (Piece h)} {J : Masks}

theorem cascade_before (u : X.n = a) (n : Nat) (J : Masks) (l : i < a) :
    (run (cascade a n J) X).pin j i y ↔ X.pin j i y := by
  induction n generalizing a J X with
  | zero => rfl
  | succ n ih =>
    have k : (Slot.mk a (J 0)).pos ≤ X.n := Nat.le_of_eq u.symm
    rw [cascade,run]
    change (run _ (plant _ X)).pin _ _ _ ↔ _
    rw [ih (by rw [plant_n k,u]) _ (by omega),plant_before k l]

theorem cascade_at (u : X.n = a) (J : Masks) (l : i < n)
    (m : 0 < j) (w : j < h+2) (b : y < X.body.size) :
    (run (cascade a n J) X).pin j (a+i) y ↔
      enabled (J i) j ∧ (y = 0 ∨ X.body.E j 0 y) := by
  induction n generalizing a J X i with
  | zero => omega
  | succ n ih =>
    have k : (Slot.mk a (J 0)).pos ≤ X.n := Nat.le_of_eq u.symm
    rw [cascade,run]
    change (run _ (plant _ X)).pin _ _ _ ↔ _
    cases i with
    | zero =>
      have v := cascade_before (j:=j) (y:=y) (a:=a+1) (X:=plant ⟨a,J 0⟩ X)
        (by rw [plant_n k,u]) n (Masks.tail J) (Nat.lt_succ_self a)
      apply v.trans
      exact (plant_at k m w b).trans (by simp only [source,u,if_true])
    | succ i =>
      have z := ih (a:=a+1) (X:=plant ⟨a,J 0⟩ X) (i:=i) (by rw [plant_n k,u])
        (Masks.tail J) (by omega) (by rw [plant_body];exact b)
      rw [plant_body,Nat.add_right_comm a 1 i] at z
      exact z

namespace Spine

def crossing (P : Spine (Piece h)) (J : Masks) : Ink :=
  fun j x y => P.feed
    (fun k i => enabled (J i) k ∧ (y = 0 ∨ P.close.body.E k 0 y)) j x

def spiral (J : Masks) : Nat → Nat → Spine (Piece h) → Piece h
  | 0, _, P => P.close
  | q+1, a, P => P.fill (spiral J q (a+P.count) (P.move (cascade a P.count J)))

end Spine

theorem Bank.spiral (b : Bank a P) (J : Masks) (q : Nat) :
    Series P.close (Spine.spiral J q a P) (P.crossing J) q := by
  induction q generalizing a P with
  | zero => exact series_zero _ _
  | succ q ih =>
    let r := cascade a P.count J
    have l : Fits a r := cascade_fits _ _ _
    have u : Bank (a+P.count) (P.move r) := by
      simpa only [r,cascade_len] using b.move l
    have k : (P.move r).crossing J = P.crossing J := by
      funext j x y
      rw [Spine.crossing,Spine.crossing,b.body_move l,b.feed_move l]
    have g := ih u
    rw [k] at g
    have m := g.n.trans u.n
    rw [Spine.spiral]
    apply g.prepend (b.seam m) (b.body_move l)
    · intro j i y d _
      rw [←b.run_close l]
      exact cascade_before b.n _ _ (by rw [←b.n];exact d)
    intro j x k y h1 _ h2 yb
    rw [Spine.port,Spine.crossing,Spine.feed,Spine.feed]
    apply or_congr Iff.rfl
    apply exists_congr
    intro i
    by_cases t : i < P.count
    · have v := g.pins j (a+i) k y h2 (by rw [b.body_move l];exact yb)
      rw [b.body_move l] at v
      rw [v,←b.run_close l]
      by_cases u : 0 < j
      · rw [cascade_at b.n J t u h1 yb]
      have o : j = 0 := by omega
      subst j
      have off : ¬(run r P.close).pin 0 (a+i) y :=
        fun e => by have := ((run r P.close).dom e).1;omega
      simp [off,enabled]
    simp [t]

end Frame
