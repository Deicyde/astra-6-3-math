import PivotBasic

/-! Primitive recursive bounded maximization, division and a pairing
function with primitive recursive projections. -/
namespace FiniteCopy
open Ranks

def scan (P : Nat → Prop) [DecidablePred P] : Nat → Nat
  | 0 => 0
  | n+1 => if P (n+1) then n+1 else scan P n

variable {X : Type} {V : Inputs X} {f : Nat → Nat} {a b : X → Nat}
  {P : Nat → Prop} [DecidablePred P] {i n d : Nat}

theorem scan_bound (P : Nat → Prop) [DecidablePred P] (n : Nat) : scan P n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [scan]; split <;> omega

theorem scan_spec (l : i ≤ n) (p : P i) : P (scan P n) ∧ i ≤ scan P n := by
  induction n with
  | zero =>
    have e : i = 0 := by omega
    subst i
    exact ⟨p,Nat.le_refl _⟩
  | succ n ih =>
    rw [scan]
    split
    · exact ⟨by assumption,l⟩
    next h =>
      have ne : i ≠ n+1 := by rintro rfl; contradiction
      exact ih (by omega)

theorem scan_max (l : i ≤ n) (p : P i) (maximal : ∀ j, j ≤ n → P j → j ≤ i) :
    scan P n = i :=
  Nat.le_antisymm (maximal _ (scan_bound _ _) (scan_spec l p).1) (scan_spec l p).2

theorem Built.scan (A : Built f V a) (P : X → Nat → Prop) [∀ z, DecidablePred (P z)]
    (q : Checks f (more V) (fun z => P z.1 (z.2.1+1))) :
    Built f V (fun z => FiniteCopy.scan (P z) (a z)) := by
  apply (Built.loop .zero (q.branch Built.index.succ Built.prev) A).congr
  intro z
  induction a z with
  | zero => rfl
  | succ n ih => rw [foldNum,FiniteCopy.scan,ih]

theorem scan_div (n d : Nat) :
    (if d = 0 then 0 else scan (fun i => i*d ≤ n) n) = n/d := by
  split
  · next h => rw [h,Nat.div_zero]
  next h =>
    have pos : 0 < d := by omega
    exact scan_max (Nat.div_le_self _ _) (Nat.div_mul_le_self _ _)
      (fun _ _ l => (Nat.le_div_iff_mul_le pos).mpr l)

theorem Built.div (A : Built f V a) (B : Built f V b) : Built f V (fun z => a z / b z) :=
  (B.choose0 .zero (A.scan (fun z i => i*b z ≤ a z)
    ((Built.index.succ.mul B.up).le A.up))).congr (fun _ => scan_div _ _)

theorem Built.mod (A : Built f V a) (B : Built f V b) : Built f V (fun z => a z % b z) := by
  apply (A.sub (B.mul (A.div B))).congr
  intro z
  have q := Nat.mod_add_div (a z) (b z)
  omega

def rootFloor (n : Nat) := scan (fun i => i*i ≤ n) n
def leftNum (n : Nat) := n - rootFloor n * rootFloor n
def rightNum (n : Nat) := rootFloor n - leftNum n

theorem pair_ge (a b : Nat) : a+b ≤ pair a b := by
  by_cases z : a+b=0
  · omega
  have l := Nat.mul_le_mul_left (a+b) (by omega : 1 ≤ a+b)
  rw [Nat.mul_one] at l
  unfold pair
  omega

theorem pair_mono {a b x y : Nat} (l : a ≤ x) (r : b ≤ y) : pair a b ≤ pair x y :=
  Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add l r) (Nat.add_le_add l r)) l

theorem root_pair (a b : Nat) : rootFloor (pair a b) = a+b := by
  apply scan_max (P := fun i => i*i ≤ pair a b) (pair_ge a b)
    (Nat.le_add_right ((a+b)*(a+b)) a)
  intro i _ p
  apply Nat.le_of_not_gt
  intro l
  exact Nat.not_le_of_lt (Nat.lt_of_lt_of_le (band _ _) (Nat.mul_le_mul l l)) p

@[simp] theorem left_pair (a b : Nat) : leftNum (pair a b) = a := by
  rw [leftNum,root_pair,pair]
  omega

@[simp] theorem right_pair (a b : Nat) : rightNum (pair a b) = b := by
  rw [rightNum,root_pair,left_pair]
  omega

theorem Built.pair (A : Built f V a) (B : Built f V b) :
    Built f V (fun z => Ranks.pair (a z) (b z)) :=
  ((A.add B).mul (A.add B)).add A

theorem Built.root (A : Built f V a) : Built f V (fun z => rootFloor (a z)) :=
  A.scan (fun z i => i*i ≤ a z) ((Built.index.succ.mul Built.index.succ).le A.up)

theorem Built.left (A : Built f V a) : Built f V (fun z => leftNum (a z)) :=
  A.sub (A.root.mul A.root)

theorem Built.right (A : Built f V a) : Built f V (fun z => rightNum (a z)) :=
  A.root.sub A.left

end FiniteCopy
