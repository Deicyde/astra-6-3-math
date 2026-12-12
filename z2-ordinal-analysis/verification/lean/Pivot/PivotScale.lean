import PivotStars

/-! Multiplying the width before a copy. Each old position becomes a
group of s consecutive positions with the same block number. -/
namespace FiniteCopy
open Graph

def cap (s x : Nat) := s*x + (s-1)

def Action.dilate (s : Nat) (A : Action) : Action :=
  ⟨s*A.pivot,A.row,A.digit,cap s A.through⟩

variable {G B : Graph} {a b s d k i j x y z m t : Nat} {A : Action}

theorem cap_len (p : 0 < s) (x : Nat) : cap s x + 1 = s*(x+1) := by
  rw [cap,Nat.mul_succ]; omega

theorem cap_ge (s : Nat) (l : x ≤ y) : s*x ≤ cap s y :=
  Nat.le_trans (Nat.mul_le_mul_left _ l) (Nat.le_add_right _ _)

theorem cap_near (l : x ≤ y) (ds : d < s) : s*x+d ≤ cap s y := by
  have m := Nat.mul_le_mul_left s l
  rw [cap]
  omega

theorem scaled_lt (l : x < y) (ds : d < s) : s*x+d < s*y := by
  have m := Nat.mul_le_mul_left s l
  rw [Nat.mul_succ] at m
  omega

theorem scale_place (s a b x i d : Nat) :
    place (s*a) (s*b) i (s*x+d) = s * place a b i x + d := by
  rw [place,place,Nat.mul_add,←Nat.mul_assoc,Nat.mul_sub]
  omega

theorem scaled (ab : a < b) (ds : d < s) (x : Nat) :
    block (s*a) (s*b) (s*x+d) = block a b x ∧
    old (s*a) (s*b) (s*x+d) = s * old a b x + d := by
  have sb := Nat.mul_lt_mul_of_pos_left ab (Nat.lt_of_le_of_lt (Nat.zero_le _) ds)
  by_cases ax : a ≤ x
  · have sy : s*a ≤ s * old a b x + d := Nat.le_trans
      (Nat.mul_le_mul_left s (old_ge ax _)) (Nat.le_add_right _ _)
    have yb := scaled_lt (old_lt ab x) ds
    have eq : place (s*a) (s*b) (block a b x) (s * old a b x + d) = s*x+d := by
      rw [scale_place,place_old ab]
    exact ⟨eq ▸ (block_place sy yb (block a b x)),eq ▸ (old_place sy yb (block a b x))⟩
  have xb : x < b := by omega
  rw [block_zero ab xb,old_fixed ab xb,block_zero sb (scaled_lt xb ds),
    old_fixed sb (scaled_lt xb ds)]
  exact ⟨rfl,rfl⟩

theorem scaled_head (ab : a < b) (p : 0 < s) (x : Nat) :
    block (s*a) (s*b) (s*x) = block a b x ∧
    old (s*a) (s*b) (s*x) = s * old a b x := scaled ab p x

theorem local_scale (ab : a < b) (p : 0 < s) (x y : Nat) :
    Local (s*a) (s*b) (s*x) (s*y) ↔ Local a b x y := by
  rw [Local,Local,(scaled_head ab p _).1,(scaled_head ab p _).1]
  exact or_congr (Nat.mul_lt_mul_left p) Iff.rfl

theorem Action.Valid.dilate (q : A.Valid G) (p : 0 < s) (len : B.last = s*G.last)
    (pivot : B.Edge A.row (s*A.pivot) (s*G.last)) :
    (A.dilate s).Valid B := by
  refine ⟨q.pos,?_,q.digit,?_,?_⟩
  · rw [len];exact pivot
  · rw [len];exact cap_ge _ q.before
  change cap s A.through + 1 ≤ B.last + (B.last - s*A.pivot)*A.digit
  rw [cap_len p,len,←Nat.mul_sub,Nat.mul_assoc,←Nat.mul_add]
  exact Nat.mul_le_mul_left _ q.fits

end FiniteCopy
