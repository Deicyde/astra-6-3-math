import PivotSupply

/-! A finite implication from a completed high clock to a first
successful test. The max with the constant is unnecessary past it. -/
namespace FiniteCopy
open Graph

variable {x h H t : Nat} {b : Nat → Nat → Nat} {f : Nat → Nat}

theorem EmptyAt.drop (e : EmptyAt (h+1) x t) (pos : 0 < x) :
    EmptyAt h (x+1) (t-1) :=
  safe_iff.mp (e.safe.path (seed_path h (b := 1) (by decide))
    (by rw [Fits];exact ⟨pos,trivial⟩) (by simp))

theorem EmptyAt.lower (e : EmptyAt H x t) (pos : 0 < x) (l : h ≤ H) :
    EmptyAt h x t := by
  induction l with
  | refl => exact e
  | step _ ih =>
    exact ih (safe_iff.mp ((e.drop pos).safe.relax (Nat.le_succ _) (Nat.sub_le _ _)))

theorem height_time (pos : 0 < x) (l : h ≤ H) :
    duration h (x+(H-h)) + (H-h) ≤ duration H x := by
  induction l generalizing x with
  | refl => simp
  | @step n hl ih =>
    have z := duration_empty (n+1) x
    have lt : 0 < duration n.succ x := duration_pos _ _
    have v : duration n (x+1) ≤ duration n.succ x - 1 := duration_min (z.drop pos)
    have b := ih (x := x+1) (Nat.zero_lt_succ _)
    rw [Nat.succ_sub hl,show x+(n-h).succ = x+1+(n-h) by omega]
    omega

def ClockBound (h : Nat) (b : Nat → Nat → Nat) :=
  ∃ c, 0 < c ∧ ∀ n x t, c ≤ x → n ≤ x → EmptyAt h x t →
    ∃ i, FirstOf b n i ∧ i+3 < t

theorem ClockBound.higher (q : ClockBound h b) (l : h ≤ H) : ClockBound H b := by
  obtain ⟨c,p,e⟩ := q
  exact ⟨c,p,fun n x t a d z => e n x t a d (z.lower (Nat.lt_of_lt_of_le p a) l)⟩

theorem ClockBound.first (q : ClockBound h b) :
    ∃ c, ∀ n, FirstOf b n (bounded b n (duration h (max n c))) := by
  obtain ⟨c,_,e⟩ := q
  refine ⟨c,fun n => ?_⟩
  obtain ⟨i,w,t⟩ := e n _ _ (Nat.le_max_right n c) (Nat.le_max_left _ _) (duration_empty _ _)
  rw [bounded_first _ w (by omega)]
  exact w

theorem ClockBound.pr (q : ClockBound h b) (v : PR2 Nat.succ b)
    {g : Nat → Nat → Nat} (post : PR2 Nat.succ g)
    (r : ∀ n i, FirstOf b n i → f n = g n i) : PR (duration h) f := by
  obtain ⟨c,_,e⟩ := q
  have w (n : Nat) : FirstOf b n (bounded b n (duration h (n+c))) := by
    obtain ⟨i,p,t⟩ := e n _ _ (Nat.le_add_left c n) (Nat.le_add_right _ _) (duration_empty _ _)
    rw [bounded_first _ p (by omega)]
    exact p
  exact ((post.transfer _).apply (PR.input _) (Built.bounded (v.transfer _) (PR.input _)
    (Built.ask (Built.add (PR.input _) (.const c))))).congr (fun n => (r n _ (w n)).symm)

theorem ClockBound.barrier (q : ClockBound h b) (spec : ∀ n i, b n i = 0 → EmptyAt H n i) :
    H < h := by
  obtain ⟨c,p,e⟩ := q
  apply Nat.lt_of_not_ge
  intro l
  obtain ⟨i,w,t⟩ := e c _ _ (Nat.le_refl _) (Nat.le_refl _)
    ((duration_empty H c).lower p l)
  have := duration_min (spec _ _ w.1)
  omega

namespace Proof

variable {R : Arithmetic} {a k : Nat} {p : Proof}

theorem budget (v : R.lang.Primitive) (s : Search.BooleanTest R)
    (eq : Search.Equations R) (ok : p.accepts R [rhs Search.total] = true) :
    ClockBound p.seedHeight (Search.live R) := by
  obtain ⟨j,m⟩ := v.price
  refine ⟨p.toSearch.offset R j 1 + 1,Nat.zero_lt_succ _,?_⟩
  intro n x t l r e
  obtain ⟨i,y,z,_⟩ := witness eq s m ok (by omega) r e
  exact ⟨i,y.firstOf,z⟩

theorem bounded_by_tables (v : R.lang.Primitive) (s : Binary (R.lang.aux a))
    (ok : p.accepts R [rhs (asksZero a)] = true) (l : 3 ≤ k)
    (w : Supply (Expand.system R a) k (p.instances.map (Expand.form a))) :
    ClockBound (k+4) (R.lang.aux a) := by
  let t := askTables ok l w
  exact (budget (R := Expand.system R a) (Expand.primitive v a) s
    (Expand.equations R a) t.accepted).higher (Tiny_height l t)

end Proof
end FiniteCopy
