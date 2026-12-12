import PivotClockCode

/-! The successive classes of functions primitive recursive in one
BM4 clock form a strict hierarchy, starting at height one. -/
namespace FiniteCopy

variable {X : Type} {V : Inputs X} {f g : Nat → Nat} {h H n t : Nat}
  {a b d : X → Nat}

theorem Built.duration (l : Built f V a) (p : Built f V b) (k : Built f V d)
    (lim : ∀ z, FiniteCopy.duration (a z) (b z) ≤ d z) :
    Built f V (fun z => FiniteCopy.duration (a z) (b z)) := by
  have test := k.scan (fun z i => Numeric.run (a z) (b z) i ≠ 0)
    ((l.up.run p.up Built.index.succ).eq .zero).not
  apply test.succ.congr
  intro z
  have pos := duration_pos (a z) (b z)
  have bd := lim z
  have iff (i : Nat) : Numeric.run (a z) (b z) i ≠ 0 ↔
      i < FiniteCopy.duration (a z) (b z) := by
    rw [ne_eq,Numeric.empty_iff,←duration_iff]
    omega
  have e := scan_max (P := fun i => Numeric.run (a z) (b z) i ≠ 0)
    (by omega : FiniteCopy.duration (a z) (b z)-1 ≤ d z)
    ((iff _).mpr (by omega)) (fun i _ q => by have := (iff i).mp q;omega)
  rw [e]
  omega

theorem clock_in_duration (h : Nat) : PR (duration h) (clock h) :=
  Built.add (PR.input _) (PR.refl _)

theorem duration_in_clock (h : Nat) : PR (clock h) (duration h) := by
  apply (Built.sub (PR.refl (clock h)) (PR.input (clock h))).congr
  intro z
  simp only [clock,id]
  omega

theorem PR.duration_iff (h : Nat) (f : Nat → Nat) :
    PR (duration h) f ↔ PR (clock h) f :=
  ⟨(duration_in_clock h).trans,(clock_in_duration h).trans⟩

theorem previous_clock (p : 0 < h) : PR (clock (h+1)) (clock h) := by
  have idn := PR.input (clock (h+1))
  refine Built.add idn (Built.duration (.const h) idn (Built.ask (Built.succ (Built.succ idn))) ?_)
  intro z
  have hi := adjacent p z
  have lo : clock h z ≤ jump h z (z+3) :=
    Nat.le_trans (clock_mono h (Nat.le_add_right _ _)) ((clock_growing h).lift (Nat.zero_le z) _)
  exact Nat.le_trans (Nat.le_add_left _ z) (Nat.le_trans lo (Nat.le_of_lt hi))

theorem PR.raise (p : 0 < h) (l : h ≤ H) (b : PR (clock h) f) : PR (clock H) f := by
  induction l with
  | refl => exact b
  | @step n hn ih => exact (previous_clock (Nat.lt_of_lt_of_le p hn)).trans ih

theorem PR.duration_dominates (p : 0 < h) (q : PR (duration h) f) :
    ∃ n, ∀ x, n ≤ x → f x < duration (h+1) x := by
  have b : PR (clock h) (fun x => x + f x) :=
    Built.add (PR.input _) ((PR.duration_iff _ _).mp q)
  obtain ⟨n,s⟩ := b.dominated p
  exact ⟨n,fun x l => Nat.lt_of_add_lt_add_left (s x l)⟩

/-- Inclusion plus a concrete separating function. -/
theorem strict_clocks (p : 0 < h) (l : h < H) :
    (∀ g, PR (duration h) g → PR (duration H) g) ∧
    PR (duration H) (duration H) ∧ ¬ PR (duration h) (duration H) := by
  refine ⟨fun g u => (PR.duration_iff H g).mpr
    (PR.raise p (Nat.le_of_lt l) ((PR.duration_iff h g).mp u)), PR.refl _,?_⟩
  intro no
  exact no_clock p (((PR.duration_iff h _).mp no).trans
    ((clock_in_duration H).trans (PR.raise (Nat.zero_lt_succ _) l (PR.refl _))))

theorem clock_order (p : 0 < h) (q : 0 < H) : PR (duration H) (duration h) ↔ h ≤ H := by
  constructor
  · intro d
    exact Nat.le_of_not_gt (fun l => (strict_clocks q l).2.2 d)
  intro l
  exact (PR.duration_iff _ _).mpr (PR.raise p l (duration_in_clock h))

/-- Any oracle-primitive-recursive function, with its own fixed height,
is eventually dominated at the first strictly greater height. -/
theorem clock_dominates (p : 0 < h) (l : h < H) (q : PR (duration h) f) :
    ∃ n, ∀ x, n ≤ x → f x < duration H x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_trans p l))
  have hj := Nat.le_of_lt_succ l
  exact PR.duration_dominates (Nat.lt_of_lt_of_le p hj)
    ((PR.duration_iff _ _).mpr (PR.raise p hj ((PR.duration_iff _ _).mp q)))

end FiniteCopy
