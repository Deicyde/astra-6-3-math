import TriangleBudget

/-! The maximum time over all graphs in a finite rectangle of
parameters is attained by the clique. Varying the width recovers
the exact diagonal clock. -/
namespace FiniteCopy
open Graph

variable {G F B : Graph} {h k b d x y t : Nat} {u : List Nat}

theorem native_clique (h b : Nat) : (seed (h+1)).Native b (clique h b) := by
  cases b with
  | zero =>
    refine .delete rfl ⟨Nat.zero_le _,?_⟩
    intro j x y yl
    have l : y ≤ 0 := yl
    exact ⟨fun e => (Nat.not_lt_of_ge (Nat.le_trans l (Nat.zero_le x)) e.lt).elim,
      fun e => (Nat.not_lt_of_ge (Nat.le_trans l (Nat.zero_le x)) e.lt).elim⟩
  | succ n =>
    have p := seed_path h (Nat.zero_lt_succ n)
    cases p with
    | cons s tail => cases tail; exact s

theorem clique_cap (h b x : Nat) : ∃ t, Cap (clique h b) x t := by
  have d := (duration_empty (h+1) (b+x)).safe.digit (native_clique h b) (Nat.le_add_right _ _)
  exact ⟨_, (d.cap (clique_forest _ _) (clique_height _ _)).relax (by omega) (Nat.le_refl _)⟩

/-- The graph has b+1 vertices. The play includes the last deletion. -/
noncomputable def widthTime (h b x : Nat) := (least_hit (clique_cap h b x)).choose

theorem width_cap (h b x : Nat) : Cap (clique h b) x (widthTime h b x) :=
  (least_hit (clique_cap _ _ _)).choose_spec.1

theorem width_min (c : Cap (clique h b) x t) : widthTime h b x ≤ t :=
  (least_hit (clique_cap _ _ _)).choose_spec.2 _ c

theorem width_pos (h b x : Nat) : 0 < widthTime h b x := (width_cap h b x).safe.pos

theorem width_mono (hh : h ≤ k) (bb : b ≤ d) (xx : x ≤ y) :
    widthTime h b x ≤ widthTime k d y := by
  have high : (clique h b).Height k := fun _ _ _ e => Nat.le_trans (clique_height _ _ e) hh
  exact width_min (((width_cap k d y).subword ⟨_,high.clique bb⟩).relax xx (Nat.le_refl _))

theorem width_bound (z : G.Height h) (bnd : G.last ≤ b) (w : G.Walk u F) (l : Fits x u) :
    u.length+1 ≤ widthTime h b x :=
  (width_cap h b x).subword ⟨_,z.clique bnd⟩ _ _ w l

theorem width_attained (h b x : Nat) :
    ∃ u F, (clique h b).Walk u F ∧ Fits x u ∧ u.length+1=widthTime h b x ∧ F.last=0 :=
  (width_cap h b x).attained (fun _ => width_min)

theorem width_iff : widthTime h b x ≤ t ↔
    Matrix.play (YesMetaZFC.BMS.expand (YesMetaZFC.BMS.seed (h+1)) b) (linear x t) = [] := by
  have d := (Matrix.Exact.seed (h+1)).choose_spec.1.native_exact
    (clique_forest _ _) (native_clique h b)
  rw [←free_iff (clique_forest _ _) (clique_height _ _) d]
  exact ⟨fun l => (width_cap _ _ _).relax (Nat.le_refl _) l,width_min⟩

theorem width_seed (h x : Nat) : duration (h+1) x = widthTime h x (x+1) + 1 := by
  have eq (t : Nat) : duration (h+1) x ≤ t+1 ↔ widthTime h x (x+1) ≤ t := by
    rw [duration_iff,EmptyAt,linear,Matrix.play_cons,width_iff]
  have k := (eq _).mpr (Nat.le_refl _)
  have p := duration_pos (h+1) x
  have j := (eq (duration (h+1) x-1)).mp (by omega)
  omega

theorem seed_width (h x : Nat) : duration h x = widthTime h 1 x := by
  have s := free_iff (x:=x) (t:=widthTime h 1 x) (G:=Graph.seed h) (clique_forest _ _) (clique_height _ _)
    (Matrix.Exact.seed h)
  apply Nat.le_antisymm
  · exact duration_min (s.mp (width_cap _ _ _))
  exact width_min ((duration_empty h x).safe.cap (clique_forest _ _) (clique_height _ _))

end FiniteCopy
