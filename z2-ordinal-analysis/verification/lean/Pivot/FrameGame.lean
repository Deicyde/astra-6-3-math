import FramePanel
import PivotGraph

/-! A positional specification of one copy, using zero for the
lowest physical color. The retained part has width p, the copied
block width d. Digit q gives exactly q+1 copies. -/
namespace Frame.Panel

open FiniteCopy.Graph

def loc (p d i x : Nat) := p + (d*i + x)

variable {h j i k x y z p d s q : Nat} {A B D : Panel h}

theorem loc_add (a p d i x : Nat) :
    loc (a+p) d i x = a+loc p d i x := by simp [loc,Nat.add_assoc]

@[simp] theorem loc_zero (p d x : Nat) : loc p d 0 x = p+x := by simp [loc]

theorem loc_next (p d i x : Nat) : loc p d (i+1) x = d+loc p d i x := by
  rw [loc,loc,Nat.mul_succ];omega

theorem loc_lo (p d i x : Nat) : p ≤ loc p d i x := Nat.le_add_right _ _

theorem loc_hi (a : i ≤ q) (b : y < d) (p : Nat) : loc p d i y < p+d*(q+1) := by
  have := Nat.mul_le_mul_left d a
  rw [loc,Nat.mul_succ];omega

theorem loc_lt (a : i < k) (b : x < d) (p y : Nat) : loc p d i x < loc p d k y := by
  have m := Nat.mul_le_mul_left d a
  rw [Nat.mul_succ] at m
  unfold loc;omega

theorem loc_all (a : x < p+d*(q+1)) :
    x < p ∨ ∃ i y, i ≤ q ∧ y < d ∧ x = loc p d i y := by
  by_cases u : x < p
  · exact .inl u
  have pos : d > 0 := by
    cases d with
    | zero => simp at a;omega
    | succ => omega
  refine .inr ⟨(x-p)/d,(x-p)%d,?_,Nat.mod_lt _ pos,?_⟩
  · have b : (x-p)/d < q+1 := by
      rw [Nat.div_lt_iff_lt_mul pos,Nat.mul_comm];omega
    omega
  have := Nat.mod_add_div (x-p) d
  unfold loc;omega

structure Top (A : Panel h) (p s : Nat) : Prop where
  edge : A.E s p (A.size-1)
  high : ∀ ⦃j x⦄, A.E j x (A.size-1) → j ≤ s
  near : ∀ ⦃x⦄, A.E s x (A.size-1) → x ≤ p

def Quiet (A : Panel h) := ∀ ⦃j x⦄, ¬A.E j x (A.size-1)

theorem Top.bound (t : A.Top p s) : s < h+2 ∧ p < A.size-1 :=
  ⟨(A.dom t.edge).1,(A.dom t.edge).2.1⟩

theorem Top.unique {p' s'} (a : A.Top p s) (b : A.Top p' s') : p = p' ∧ s = s' := by
  have e := Nat.le_antisymm (b.high a.edge) (a.high b.edge)
  subst s'
  exact ⟨Nat.le_antisymm (b.near a.edge) (a.near b.edge),rfl⟩

structure Echo (A B : Panel h) (p d s q : Nat) : Prop where
  pos : 0 < d
  src : A.size = p+d+1
  dst : B.size = p+d*(q+1)
  keep : ∀ j x y, j < h+2 → x < y → y < p → (B.E j x y ↔ A.E j x y)
  past : ∀ j x i y, j < h+2 → x < p → i ≤ q → y < d →
    (B.E j x (loc p d i y) ↔ A.E j x (p+y))
  inside : ∀ j i x y, j < h+2 → i ≤ q → x < y → y < d →
    (B.E j (loc p d i x) (loc p d i y) ↔ A.E j (p+x) (p+y))
  cross : ∀ j i k x y, j < h+2 → i < k → k ≤ q → x < d → y < d →
    (B.E j (loc p d i x) (loc p d k y) ↔
      j < s ∧ A.E j (p+x) (p+d) ∧ (y = 0 ∨ A.E j p (p+y)))

theorem Echo.unique (b : A.Echo B p d s q) (c : A.Echo D p d s q) : B = D := by
  apply ext (b.dst.trans c.dst.symm)
  intro j x y l xy u
  rw [b.dst] at u
  rcases loc_all u with t|⟨k,y,m,z,rfl⟩
  · rw [b.keep _ _ _ l xy t,c.keep _ _ _ l xy t]
  rcases loc_all (Nat.lt_trans xy u) with t|⟨i,x,n,w,rfl⟩
  · rw [b.past _ _ _ _ l t m z,c.past _ _ _ _ l t m z]
  rcases Nat.lt_trichotomy i k with a|rfl|a
  · rw [b.cross _ _ _ _ _ l a m w z,c.cross _ _ _ _ _ l a m w z]
  · have g : x < y := by unfold loc at xy;omega
    rw [b.inside _ _ _ _ l n g z,c.inside _ _ _ _ l n g z]
  have := loc_lt a z p x;omega

/-- Digit zero also obeys the block equations. -/
theorem echo_zero (l : A.size = p+d+1) (m : 0 < d) (s : Nat) :
    A.Echo A.drop p d s 0 := by
  refine ⟨m,l,by rw [drop_size,l,Nat.mul_one,Nat.add_sub_cancel],?_,?_,?_,?_⟩
  · intros;apply drop_in;omega
  · intro j x i y _ _ b _
    rw [show i=0 by omega,loc_zero];apply drop_in;omega
  · intro j i x y _ b _ _
    rw [show i=0 by omega,loc_zero,loc_zero];apply drop_in;omega
  intros;omega

inductive Child : Panel h → Panel h → Prop where
  | delete {A : Panel h} (pos : 0 < A.size) : Child A.drop A
  | more {A B : Panel h} {p d s q : Nat} (top : A.Top p s) (e : A.Echo B p d s q) :
      Child B A

def Win (A : Panel h) := Acc Child A

theorem Win.down (a : A.Win) (b : Child B A) : B.Win := Acc.inv a b

theorem quiet_win (a : A.Quiet) (u : A.drop.Win) : A.Win := by
  apply Acc.intro
  intro B b
  cases b with
  | delete => exact u
  | more top => exact False.elim (a top.edge)

theorem empty_win (m : A.size = 0) : A.Win := by
  apply Acc.intro
  intro B b
  cases b with
  | delete => omega
  | more top => have := top.bound;omega

theorem single_win (m : A.size = 1) : A.Win := by
  apply quiet_win _ (empty_win (by rw [drop_size,m]))
  intro j x e
  have := A.dom e;omega

theorem Top.win (a : A.Top p s) (m : A.size = p+d+1)
    (f : ∀ q, ∃ B, A.Echo B p d s q ∧ B.Win) : A.Win := by
  apply Acc.intro
  intro B b
  cases b with
  | delete =>
    have := a.bound
    obtain ⟨_,u,w⟩ := f 0
    rw [(echo_zero m (by omega) s).unique u]
    exact w
  | @more _ _ p' d' s' q top e =>
    obtain ⟨rfl,rfl⟩ := a.unique top
    obtain ⟨_,u,w⟩ := f q
    have t := e.src
    obtain rfl : d = d' := by omega
    rw [e.unique u]
    exact w

end Frame.Panel
