import PivotPrimitive

/-! Separation of adjacent heights. We bound every primitive recursion
relative to a clock by a fixed finite level above that clock. -/
namespace FiniteCopy

variable {X : Type} {V : Inputs X} {a n : X → Nat} {b : X × Nat × Nat → Nat}
  {f g : Nat → Nat} {h i k u v x y : Nat}

structure Growing (f : Nat → Nat) : Prop where
  big : ∀ x, x+1 ≤ f x
  mono : ∀ ⦃x y⦄, x ≤ y → f x ≤ f y

theorem Growing.up (m : Growing f) (x : Nat) : x ≤ f x :=
  Nat.le_trans (Nat.le_succ _) (m.big x)

theorem Growing.iter (m : Growing f) (k : Nat) : Growing (stages f k) := by
  refine ⟨stages_big m.big k,?_⟩
  intro x y l
  induction k generalizing x y with
  | zero => exact m.mono l
  | succ k ih =>
    exact Nat.le_trans
      (iterate_mono (f := stages f k) (fun {_ _} q => ih q) (Nat.succ_le_succ l) _)
      (iterate_steps (fun z => Nat.le_trans (Nat.le_succ _) (stages_big m.big k z))
        (Nat.succ_le_succ l) _)

theorem Growing.iter_le (m : Growing f) (l : u ≤ x+1) (n : i ≤ x+1) (k : Nat) :
    iterate (stages f k) u i ≤ stages f (k+1) x :=
  Nat.le_trans (iterate_mono (f := stages f k) (fun {_ _} q => (m.iter k).mono q) l _)
    (iterate_steps (m.iter k).up n _)

theorem Growing.lift (m : Growing f) (l : i ≤ k) (x : Nat) :
    stages f i x ≤ stages f k x := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    exact Nat.le_trans ih (m.iter_le (Nat.le_succ x) (Nat.zero_lt_succ x : 1 ≤ x+1) k)

theorem Growing.twice (m : Growing f) (k : Nat) (pos : 0 < x) :
    stages f k (stages f k x) ≤ stages f (k+1) x :=
  m.iter_le (Nat.le_succ x) (by omega : 2 ≤ x+1) k

def Bounded (V : Inputs X) (z : X) (x : Nat) := ∀ v, V v → v z ≤ x

def Pays (f : Nat → Nat) (V : Inputs X) (a : X → Nat) (k : Nat) :=
  ∀ ⦃x⦄, 0 < x → ∀ z, Bounded V z x → a z ≤ stages f k x

theorem Pays.raise (d : Pays f V a i) (m : Growing f) (l : i ≤ k) : Pays f V a k :=
  fun x p z q => Nat.le_trans (d p z q) (m.lift l x)

theorem Pays.fold (m : Growing f) (A : Pays f V a k)
    (B : Pays f (more V) b k) (N : Pays f V n k) :
    Pays f V (fun z => foldNum a b z (n z)) (k+2) := by
  intro x pos z low
  let y := stages f k x
  have l : x ≤ y := (m.iter k).up _
  have num : n z ≤ y := N pos z low
  have est (i : Nat) (lim : i ≤ n z) : foldNum a b z i ≤ iterate (stages f k) y i := by
    induction i with
    | zero => exact A pos z low
    | succ i ih =>
      have hi : y ≤ iterate (stages f k) y i :=
        iterate_steps (m.iter k).up (Nat.zero_le i) y
      rw [foldNum,iterate_succ]
      apply B (by omega) (z,i,foldNum a b z i)
      rintro v (rfl|rfl|⟨v,h,rfl⟩)
      · exact Nat.le_trans (Nat.le_trans (by omega : i ≤ n z) num) hi
      · exact ih (by omega)
      exact Nat.le_trans (low v h) (Nat.le_trans l hi)
  apply Nat.le_trans (est _ (Nat.le_refl _))
  exact Nat.le_trans (m.iter_le (Nat.le_succ y) (Nat.le_succ_of_le num) k)
    (Nat.le_trans ((m.iter (k+1)).mono (m.lift (Nat.le_succ k) x)) (m.twice (k+1) pos))

theorem Built.pays (m : Growing f) (q : Built f V a) : ∃ k, Pays f V a k := by
  induction q with
  | var h =>
    exact ⟨0,fun x _ z l => Nat.le_trans (l _ h) (m.up x)⟩
  | zero => exact ⟨0,fun _ _ _ _ => Nat.zero_le _⟩
  | succ _ ih =>
    obtain ⟨k,d⟩ := ih
    exact ⟨k+1,fun x p z l => Nat.le_trans (Nat.succ_le_succ (d p z l))
      (Nat.le_trans ((m.iter k).big _) (m.twice _ p))⟩
  | ask _ ih =>
    obtain ⟨k,d⟩ := ih
    exact ⟨k+1,fun x p z l => Nat.le_trans (m.mono (d p z l))
      (Nat.le_trans (m.lift (Nat.zero_le k) _) (m.twice _ p))⟩
  | loop _ _ _ ia ib ic =>
    obtain ⟨i,A⟩ := ia
    obtain ⟨j,B⟩ := ib
    obtain ⟨k,N⟩ := ic
    exact ⟨max i (max j k)+2,Pays.fold m (A.raise m (by omega))
      (B.raise m (by omega)) (N.raise m (by omega))⟩

theorem clock_growing (h : Nat) : Growing (clock h) := ⟨clock_big h,fun _ _ => clock_mono h⟩

theorem PR.dominated (high : 0 < h) (q : PR (clock h) g) :
    ∃ n, ∀ x, n ≤ x → g x < clock (h+1) x := by
  obtain ⟨k,d⟩ := Built.pays (clock_growing h) q
  refine ⟨k+2,?_⟩
  intro x l
  have m := clock_growing h
  have small : Bounded original x x := by rintro v (e : v = id);rw [e];exact Nat.le_refl _
  have b := (d.raise m (by omega : k ≤ x-2)) (show 0 < x by omega) x small
  have c := adjacent high (x-2)
  rw [show x-2+2=x by omega,show x-2+3=x+1 by omega] at c
  exact Nat.lt_of_le_of_lt (Nat.le_trans b ((m.iter _).mono (Nat.le_succ _))) c

theorem no_clock (high : 0 < h) : ¬PR (clock h) (clock (h+1)) := by
  intro q
  obtain ⟨n,l⟩ := q.dominated high
  exact Nat.lt_irrefl _ (l _ (Nat.le_refl n))

theorem stages_succ (k x : Nat) : stages Nat.succ k x = rate k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [stages,funext ih,rate]

theorem basic_growing : Growing Nat.succ :=
  ⟨fun _ => Nat.le_refl _, fun _ _ l => Nat.succ_le_succ l⟩

end FiniteCopy
