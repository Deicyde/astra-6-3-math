import PivotBudget

/-! If a greedy array play terminates, it bounds every finite budgeted
path from the same position. This is induction on the displayed time. -/
namespace FiniteCopy
open Graph Matrix YesMetaZFC.BMS

variable {G B F : Graph} {M : BMSArray} {x y i j a h t n : Nat}

theorem Graph.Native.has_width (s : G.Native i F) : 0 < G.last := by
  cases s with
  | expand top =>
    have := top.edge.lt
    omega
  | delete sz => omega

/-- At a proper prefix advance only the larger word. At equality we
can match the next digit with the maximum allowed digit. -/
theorem greedy_pair (f : B.Forest) (d : Display B h M) (p : G.Initial B)
    (s : G.Native i F) (small : i ≤ x) :
    ∃ A, A.Forest ∧ Exact A (expand M x) ∧ (G.Initial A ∨ F.Initial A) := by
  have len := p.length
  have l := s.has_width
  rcases Nat.eq_or_lt_of_le len with eq|lt
  · have b := s.change (p.same eq).symm
    cases b with
    | delete sz sub =>
      obtain ⟨A,j,next,v⟩ := d.next f (by omega) x
      exact ⟨A,next.forest f,v,.inr (next.previous sub (by omega))⟩
    | expand top pos sz same =>
      rename_i a r
      let t := B.last+(B.last-a)*x-1
      have q : B.Native x (B.copy a r t) :=
        .expand top (Nat.lt_of_lt_of_le pos small)
          (show t+1 = B.last+(B.last-a)*x by unfold t;omega) (.refl _)
      have lim : F.last ≤ t := by
        have := Nat.mul_le_mul_left (B.last-a) small
        unfold t
        omega
      exact ⟨_,q.forest f,d.native_exact f q,.inr
        (same.initial.trans (copy_initial _ _ _ lim))⟩
  obtain ⟨A,j,next,v⟩ := d.next f (by omega) x
  exact ⟨A,next.forest f,v,.inl (next.previous p lt)⟩

theorem greedy_budget (f : B.Forest) (d : Exact B M) (p : G.Initial B)
    (done : play M (linear x t) = []) : Safe G x t := by
  induction t generalizing x G B M with
  | zero => exact False.elim (d.shows.ne done)
  | succ t ih =>
    intro u F path fits
    cases path with
    | nil => exact Nat.zero_lt_succ _
    | @cons _ H _ i w step path =>
      rw [Fits] at fits
      rw [linear,play_cons] at done
      obtain ⟨A,ok,v,m|m⟩ := greedy_pair f d.choose_spec.1 p step fits.1
      · have l := ih ok v m done (i::w) F (.cons step path)
          (Fits.higher (x := x) (by rw [Fits]; exact fits) (Nat.le_succ x))
        exact Nat.lt_succ_of_lt l
      exact Nat.succ_lt_succ (ih ok v m done w F path fits.2)

theorem EmptyAt.safe (done : EmptyAt h x t) : Safe (Graph.seed h) x t :=
  greedy_budget (clique_forest _ _) (Exact.seed h) (Same.refl _).initial done

theorem linear_snoc (x t : Nat) : linear x (t+1) = linear x t ++ [x+t] := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [linear, ih, linear,List.cons_append, show x+1+t = x+(t+1) from by omega]

theorem EmptyAt.later (done : EmptyAt h x t) (le : t ≤ n) : EmptyAt h x n := by
  induction le with
  | refl => exact done
  | step _ ih =>
    unfold EmptyAt at ih ⊢
    rw [linear_snoc,play_append,ih,play_nil]

/-- Totality of every external greedy clock, using matrix well-foundedness
only here. The finite comparison above did not use it. -/
theorem greedy_total (h x : Nat) : ∃ t, EmptyAt h x t := by
  apply Classical.byContradiction
  intro no
  let W := fun n => play (YesMetaZFC.BMS.seed h) (linear x n)
  have nz (n : Nat) : W n ≠ [] := fun e => no ⟨n,e⟩
  have gen (n : Nat) : Matrix.Generated (W n) := ⟨h,linear x n,rfl⟩
  apply no_descent Matrix.wellFounded W
  intro n
  have eq : W (n+1) = expand (W n) (x+n) := by
    unfold W
    rw [linear_snoc,play_append];rfl
  obtain ⟨G,g,d⟩ := (gen n).model (nz n)
  obtain ⟨A,u,p,r,len⟩ := d.follow (u := [x+n]) g.forest
    (show expand (W n) (x+n) ≠ [] by rw [←eq]; exact nz _)
  have un : u ≠ [] := by intro q; rw [q] at len; contradiction
  refine ⟨gen _,gen _,?_⟩
  rw [eq]
  exact (shows_iff (p.forest g.forest) g.forest r.shows d.shows).mpr (p.strict g.forest un)

end FiniteCopy
