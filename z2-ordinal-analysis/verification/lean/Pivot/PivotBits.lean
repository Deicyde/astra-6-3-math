import PivotScan

/-! A concrete code for a bounded color graph. Each possible edge has
one bit. The offset is x + w (y + w j), where w is the number of vertices. -/
namespace FiniteCopy
open Graph Ranks

def bits (P : Nat → Prop) [DecidablePred P] : Nat → Nat
  | 0 => 0
  | n+1 => 2*bits P n + (if P n then 1 else 0)

def bit (z n i : Nat) := z / 2^(n-1-i) % 2 = 1

instance (z n i : Nat) : Decidable (bit z n i) := by unfold bit; infer_instance

variable {P : Nat → Prop} [DecidablePred P] {n i h j b x y : Nat} {G F : Graph}
  {X : Type} {V : Inputs X} {f : Nat → Nat} {A B C : X → Nat}

theorem bits_read (P : Nat → Prop) [DecidablePred P] (l : i < n) :
    bit (bits P n) n i ↔ P i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|lt
    · simp only [bit,bits,Nat.add_sub_cancel,Nat.sub_self,Nat.pow_zero,Nat.div_one]
      by_cases u : P i
      · rw [if_pos u];exact iff_of_true (by omega) u
      rw [if_neg u];exact iff_of_false (by omega) u
    rw [bit,bits,show n+1-1-i = n-1-i+1 by omega,Nat.pow_succ,Nat.mul_comm _ 2,
      ←Nat.div_div_eq_div_mul]
    have eq : (2*bits P n + (if P n then 1 else 0))/2 = bits P n := by split <;> omega
    rw [eq]
    exact ih lt

theorem Built.bits (N : Built f V A) (p : X → Nat → Prop) [∀ z,DecidablePred (p z)]
    (q : Checks f (more V) (fun z => p z.1 z.2.1)) :
    Built f V (fun z => FiniteCopy.bits (p z) (A z)) := by
  apply (Built.loop .zero (((Built.const 2).mul Built.prev).add q.indicator) N).congr
  intro z
  induction A z with
  | zero => rfl
  | succ n ih => rw [foldNum,FiniteCopy.bits,ih]

theorem Built.bit (a : Built f V A) (b : Built f V B) (c : Built f V C) :
    Checks f V (fun z => FiniteCopy.bit (A z) (B z) (C z)) :=
  ((a.div ((Built.const 2).pow (b.pred.sub c))).mod (.const 2)).eq (.const 1)

namespace Numeric

def address (w j x y : Nat) := x+w*(y+w*j)
def volume (h w : Nat) := w*(w*(h+1))

theorem address_lt {w : Nat} (l : j ≤ h) (u : x < w) (v : y < w) :
    address w j x y < volume h w := by
  have q : w*(j+1) ≤ w*(h+1) := Nat.mul_le_mul_left w (Nat.succ_le_succ l)
  rw [Nat.mul_succ _ j] at q
  have r := Nat.mul_le_mul_left w (by omega : y+w*j+1 ≤ w*(h+1))
  rw [Nat.mul_succ _ (y+w*j)] at r
  unfold address volume
  omega

def atSlot (G : Graph) (i : Nat) :=
  let w := G.last+1
  G.Edge (i/w/w) (i%w) (i/w%w)

instance (G : Graph) : DecidablePred (atSlot G) := by
  intro i
  unfold atSlot
  infer_instance

theorem at_address (xw : x ≤ G.last) (yw : y ≤ G.last) (j : Nat) :
    atSlot G (address (G.last+1) j x y) ↔ G.Edge j x y := by
  let w := G.last+1
  have l : x < w := Nat.lt_succ_of_le xw
  have r : y < w := Nat.lt_succ_of_le yw
  change (G.Edge ((x+w*(y+w*j))/w/w) ((x+w*(y+w*j))%w) ((x+w*(y+w*j))/w%w)) ↔ _
  have p : 0 < w := by omega
  rw [Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt l,Nat.zero_add,Nat.add_mul_div_left _ _ p,
    Nat.div_eq_of_lt r,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r]

/-- Code zero is reserved for the empty array. -/
def pack (h : Nat) (G : Graph) :=
  pair G.last (bits (atSlot G) (volume h (G.last+1))) + 1

def lastAt (q : Nat) := leftNum (q-1)

def marked (h q j x y : Nat) :=
  let w := lastAt q+1
  j ≤ h ∧ bit (rightNum (q-1)) (volume h w) (address w j x y)

instance (h q j x y : Nat) : Decidable (marked h q j x y) := by
  unfold marked
  infer_instance

def read (h q : Nat) : Graph := ⟨lastAt q,fun j x y => decide (marked h q j x y)⟩

theorem read_edge (h q j x y : Nat) :
    (read h q).Edge j x y ↔ x < y ∧ y ≤ lastAt q ∧ marked h q j x y := by
  simp only [read,Edge,decide_eq_true_eq]

theorem read_pack (g : G.Height h) : (read h (pack h G)).Same G := by
  have e : lastAt (pack h G) = G.last := by simp [lastAt,pack]
  refine ⟨e,?_⟩
  intro j x y
  rw [read_edge,e,marked]
  rw [e,pack,Nat.add_sub_cancel,right_pair]
  constructor
  · rintro ⟨l,u,q,b⟩
    have v := Nat.le_trans (Nat.le_of_lt l) u
    exact (at_address v u j).mp ((bits_read _ (address_lt q
      (Nat.lt_succ_of_le v) (Nat.lt_succ_of_le u))).mp b)
  intro z
  have v := Nat.le_trans (Nat.le_of_lt z.lt) z.le_last
  exact ⟨z.lt,z.le_last,g z,(bits_read _ (address_lt (g z)
    (Nat.lt_succ_of_le v) (Nat.lt_succ_of_le z.le_last))).mpr ((at_address v z.le_last j).mpr z)⟩

theorem pack_pos (h : Nat) (G : Graph) : 0 < pack h G := Nat.zero_lt_succ _

end Numeric
end FiniteCopy
