import PivotLayout

/-! A budget for arbitrary pivot actions. The deadline D is held fixed.
The remaining time is D minus the current budget, even while a private
star is spent. -/
namespace FiniteCopy
open Graph

def Funded (k h x D : Nat) (G : Graph) :=
  0 < x ∧ ∃ B, Layout k G B ∧ Meter B h x (D-x)

def schedule (k x n : Nat) := iterate (rate k) (x+1) n

variable {G B : Graph} {k h x t n D m : Nat} {A : Action}

theorem schedule_ge (k x n : Nat) : x+1+n ≤ schedule k x n := iterate_rate_ge _ _ _

theorem schedule_next (k x n : Nat) : schedule k x (n+1) = rate k (schedule k x n) :=
  iterate_succ _ _ _

theorem Layout.spent (a : Layout k G B) (m : Meter B h x (D-x)) (pos : 0 < x) :
    Meter (front k G B) h (rate k x) (D-rate k x) :=
  consume k m pos (a.last.trans (pad_size k G.last)) (a.stars _ (Nat.le_refl _))

theorem Funded.deadline (f : Funded k h x D G) : rate k x < D := by
  obtain ⟨p,_,a,m⟩ := f
  have l := (a.spent m p).safe.pos
  omega

theorem Funded.next (f : Funded k h x D G) (q : A.Valid G) (l : A.digit ≤ rate k x) :
    Funded k h (rate k x) D (A.result G) := by
  obtain ⟨p,B,a,m⟩ := f
  have next := (a.spent m p).action (a.valid q) l
  exact ⟨Nat.lt_of_lt_of_le p (rate_above _ _),_,a.copy q,
    next.relax (Nat.le_succ _) (Nat.sub_le _ _)⟩

theorem EmptyAt.fund (done : EmptyAt (h+1) x t) (pos : 0 < h)
    (enough : cap (k+2) m ≤ x) :
    Funded k h (x+1) (x+t) (clique h m) := by
  have big : 0 < cap (k+2) m := by rw [pad_size];omega
  have safe := done.safe.path (seed_path h big) (by rw [Fits]; exact ⟨enough,trivial⟩)
    (by simp)
  exact ⟨Nat.zero_lt_succ _,_,Layout.clique pos k m,clique_forest _ _,clique_height _ _,
    safe.relax (Nat.le_refl _) (by omega)⟩

/-- Only the pivot and the digit bound are tested at each stage. -/
inductive Paid (k x : Nat) : Nat → Graph → Nat → Prop where
  | stop (i G) : Paid k x i G 0
  | next {i G A n} : Action.Valid A G → A.digit ≤ schedule k x (i+1) →
      Paid k x (i+1) (A.result G) n → Paid k x i G (n+1)

theorem Paid.finish {i : Nat} (p : Paid k x i G n)
    (f : Funded k h (schedule k x i) D G) :
    schedule k x (i+n+1) < D := by
  induction p with
  | stop =>
    rw [Nat.add_zero,schedule_next]
    exact f.deadline
  | @next i G A n q l _ ih =>
    have b := f.next q (by rwa [schedule_next] at l)
    rw [←schedule_next] at b
    rw [show i+(n+1) = i+1+n by omega]
    exact ih b

/-- The final unused star pays for one extra application of the rate.
This result is uniform in the height and the number of private leaves. -/
theorem schedule_bound (done : EmptyAt (h+1) x t) (pos : 0 < h)
    (enough : cap (k+2) m ≤ x) (p : Paid k x 0 (clique h m) n) :
    schedule k x (n+1) < x+t := by
  have z := p.finish (done.fund pos enough)
  rwa [Nat.zero_add] at z

end FiniteCopy
