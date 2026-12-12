import PivotStars

/-! The absolute clock is the initial digit plus the first empty time.
Its graph and all the budget implications have finite formulations. -/
namespace FiniteCopy
open Graph Matrix YesMetaZFC.BMS

variable {G : Graph} {M : BMSArray} {h x y t n : Nat}

/-- The literal digit or zero, in case the digit is ignored. -/
theorem Matrix.Display.reply (d : Display G h M) (f : G.Forest) (p : 0 < G.last) (i : Nat) :
    ∃ F j, G.Native j F ∧ j ≤ i ∧ Exact F (expand M i) := by
  let A := G.truncate (G.last-1)
  have del : G.Native 0 A := .delete (by unfold A truncate; dsimp; omega)
    (truncate_initial _ (Nat.sub_le _ _))
  by_cases pos : 0 < i
  · by_cases hit : ∃ x, G.Edge 1 x G.last
    · obtain ⟨x,e⟩ := hit
      have top := selected_top d.colors (by decide : 0 < 1) e
      let a := G.parent (G.highest h)
      let t := G.last + (G.last-a)*i - 1
      have st : G.Native i (G.copy a (G.highest h) t) :=
        .expand top pos (show t+1 = G.last+(G.last-a)*i by unfold t;omega) (.refl _)
      exact ⟨_,i,st,Nat.le_refl i,d.native_exact f st⟩
    have eq : expand M i = expand M 0 := by rw [expand,expand,d.none f hit,d.none f hit]
    rw [eq]
    exact ⟨_,0,del,Nat.zero_le i,d.native_exact f del⟩
  rw [show i = 0 by omega]
  exact ⟨_,0,del,Nat.zero_le 0,d.native_exact f del⟩

theorem Safe.empty (s : Safe G x t) (f : G.Forest) (d : Exact G M) :
    play M (linear x t) = [] := by
  induction t generalizing G M x with
  | zero => exact False.elim (Nat.not_lt_zero _ s.pos)
  | succ t ih =>
    rw [linear,play_cons]
    rcases Nat.eq_zero_or_pos G.last with z|p
    · rw [d.choose_spec.1.last f z,play_nil]
    obtain ⟨F,j,step,small,arr⟩ := d.choose_spec.1.reply f p x
    exact ih (s.digit step small) (step.forest f) arr

theorem safe_iff : Safe (Graph.seed h) x t ↔ EmptyAt h x t :=
  ⟨fun s => s.empty (clique_forest _ _) (Exact.seed h), EmptyAt.safe⟩

theorem least_hit {P : Nat → Prop} (e : ∃ t, P t) :
    ∃ t, P t ∧ ∀ i, P i → t ≤ i := by
  obtain ⟨t,pt⟩ := e
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases a : ∃ i, i < t ∧ P i
    · obtain ⟨i,l,p⟩ := a
      exact ih _ l p
    exact ⟨t,pt,fun i h => Nat.le_of_not_gt (fun l => a ⟨i,l,h⟩)⟩

noncomputable def duration (h x : Nat) := (least_hit (greedy_total h x)).choose

noncomputable def clock (h x : Nat) := x + duration h x

theorem duration_empty (h x : Nat) : EmptyAt h x (duration h x) :=
  (least_hit (greedy_total h x)).choose_spec.1

theorem duration_min (e : EmptyAt h x t) : duration h x ≤ t :=
  (least_hit (greedy_total h x)).choose_spec.2 _ e

theorem duration_mono (h : Nat) (l : x ≤ y) : duration h x ≤ duration h y :=
  duration_min (safe_iff.mp ((duration_empty h y).safe.relax l (Nat.le_refl _)))

theorem duration_pos (h x : Nat) : 0 < duration h x := (duration_empty h x).safe.pos

theorem clock_big (h x : Nat) : x+1 ≤ clock h x := Nat.add_le_add_left (duration_pos h x) x

theorem clock_mono (h : Nat) (l : x ≤ y) : clock h x ≤ clock h y :=
  Nat.add_le_add l (duration_mono h l)

theorem clock_lt (h : Nat) (l : x < y) : clock h x < clock h y := by
  have a := duration_mono h (Nat.le_of_lt l)
  unfold clock
  omega

theorem duration_iff : duration h x ≤ t ↔ EmptyAt h x t :=
  ⟨(duration_empty h x).later,duration_min⟩

end FiniteCopy
