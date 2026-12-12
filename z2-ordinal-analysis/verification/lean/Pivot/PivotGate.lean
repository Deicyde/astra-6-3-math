import PivotPairing

/-! Arithmetical comprehension uses only one binary numerical gate
and atomic comprehension. Each gate tabulates all remaining arguments
simultaneously. -/
namespace FiniteCopy
open Formula Coordinates

def inputLine (i : Nat) : Source := mem (both (.var 1) (.var 0)) (.var (i+2))

def gate : Source := neg (inputLine 0) (inputLine 1)

def wiring (X Y : SetExp Unit) := addSet X (addSet Y unity)

variable {R : Arithmetic} {k : Nat} {Γ Δ Θ Ξ : Sequent} {s t u v : Ren}
  {A B : Source} {X Y Z : SetExp Unit}

theorem inputLine_read (i : Nat) (s t : Ren) (n : Term) (p : PairArg Unit) :
    ((inputLine i).sub (Sub.put (.numberOnly n) s).lift).sub (Sub.put p t) =
      mem (both (n.sub t.num) p.number) ((s.set i).sub t) := by
  rw [pass]
  rfl

def Table.line (l : Laws R) (a : Table R k Γ X (curry A) s) (i : Nat) (r : Ren)
    (e : r.set i = X) (h : A.uses 0 = false)
    (n : Term) (w : Slice Γ Δ t) (p : PairArg Unit) :
    Matches R k Δ (((inputLine i).sub (Sub.put (.numberOnly n) r).lift).sub (Sub.put p t))
      ((A.sub (Sub.put (.numberOnly n) s).lift).sub (Sub.put p t)) := by
  rw [inputLine_read,e]
  exact SameData.trans (a _ _ w _) (Coordinates.uncurry l _ _ _ _ _ h)

def Table.combine (l : Laws R) (a : Table R k Γ X (curry A) s) (b : Table R k Γ Y (curry B) s)
    (ha : A.uses 0 = false) (hb : B.uses 0 = false)
    (c : Table R k Δ Z gate ((wiring X Y).comp t)) (w : Slice Γ Δ t) :
    Table R k Δ Z (neg A B) (s.comp t) := by
  intro Θ u z n
  refine SameData.trans (c _ _ z n) ?_
  rw [valueOf,gate,sub,valueOf,sub]
  apply Matches.pair
  · intro Ξ v m p
    rw [Sub.assoc,Sub.assoc]
    exact (a.move (w.trans z)).line l 0 _ rfl ha n m p
  intro Ξ v m p
  rw [Sub.assoc,Sub.assoc]
  exact (b.move (w.trans z)).line l 1 _ rfl hb n m p

def Provides.gate (l : Laws R) (b : 2 ≤ k) (h : binds A B = false)
    (a : Provides R k (curry A)) (c : Provides R k (curry B)) :
    Provides R k (neg A B) := by
  rw [binds,Bool.or_eq_false_iff] at h
  intro Γ s ender
  apply a Γ s
  intro Δ t w X x
  apply c Δ (s.comp t)
  intro Θ u z Y y
  apply Provides.small (R := R) (D := FiniteCopy.gate) b Θ (wiring (X.sub u) Y)
  intro Ξ v m Z g
  apply ender _ _ ((w.trans z).trans m) Z
  rw [←Sub.assoc,←Sub.assoc]
  exact Table.combine l (x.move z) y h.1 h.2 g m

def Provides.byFee (l : Laws R) (A : Source) (b : A.fee ≤ k) : Provides R k A := by
  cases A with
  | mem | eqn => exact Provides.small b
  | neg A B =>
    rw [fee] at b
    by_cases h : binds A B = true
    · rw [if_pos h] at b
      exact Provides.small b
    rw [if_neg h,Nat.max_le,Nat.max_le] at b
    apply Provides.gate l b.1 (Bool.eq_false_iff.mpr h)
    · exact Provides.byFee l (curry A) (by rw [curry,fee_sub];exact b.2.1)
    exact Provides.byFee l (curry B) (by rw [curry,fee_sub];exact b.2.2)
termination_by A.rank
decreasing_by all_goals subst_vars; rw [curry,rank_sub,rank];omega

end FiniteCopy
