import PivotTight

/-! Lift arbitrary array plays back to graphs. An unused digit at a
terminal column is represented by deletion. The empty array is absorbing. -/
namespace FiniteCopy.Matrix
open Graph YesMetaZFC.BMS

variable {G F : Graph} {M N : BMSArray} {n h i : Nat} {u : List Nat}

theorem Display.none (d : Display G h M) (f : G.Forest) (no : ¬ ∃ x, G.Edge 1 x G.last)
    (i : Nat) : expandRaw M i = M.take G.last := by
  have empty : maximalParentRow M = Option.none := by
    obtain ⟨c,e,p⟩ := d.read _ (Nat.le_refl _)
    rw [maximalParentRow,d.width]
    simp only [e,Option.map_some,Option.getD_some,p.1]
    have s := greatest h (fun j => (YesMetaZFC.BMS.parent j M G.last).isSome)
    cases q : greatestBelow? h (fun j => (YesMetaZFC.BMS.parent j M G.last).isSome) with
    | none => rfl
    | some j =>
      obtain ⟨l,v⟩ := s.sound j q
      obtain ⟨x,hit⟩ := (d.parent f l (Nat.le_refl _)).isSome.mp v
      exact (no ⟨x,f.down (Nat.succ_le_succ (Nat.zero_le _)) hit⟩).elim
  rw [expandRaw,d.width]
  simp only [empty]

theorem Display.last (d : Display G h M) (f : G.Forest) (l : G.last = 0) (i : Nat) :
    expand M i = [] := by
  have no : ¬ ∃ x, G.Edge 1 x G.last := by
    rintro ⟨x,e⟩
    have := e.lt; omega
  rw [expand,d.none f no,l]
  rfl

theorem Display.next (d : Display G h M) (f : G.Forest) (p : 0 < G.last) (i : Nat) :
    ∃ F j, G.Native j F ∧ Exact F (expand M i) := by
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
        .expand top pos (show t+1 = G.last+(G.last-a)*i by unfold t; omega) (.refl _)
      exact ⟨_,i,st,d.native_exact f st⟩
    have eq : expand M i = expand M 0 := by rw [expand,expand,d.none f hit,d.none f hit]
    rw [eq]
    exact ⟨_,0,del,d.native_exact f del⟩
  rw [show i = 0 by omega]
  exact ⟨_,0,del,d.native_exact f del⟩

theorem Exact.follow (d : Exact G M) (f : G.Forest)
    (ne : play M u ≠ []) :
    ∃ F v, G.Path v F ∧ Exact F (play M u) ∧ v.length = u.length := by
  induction u generalizing G M with
  | nil => exact ⟨_,[],.nil _,d,rfl⟩
  | cons i u ih =>
    have l : 0 < G.last := by
      apply Nat.pos_of_ne_zero
      intro eq
      exact ne (by rw [play_cons,d.choose_spec.1.last f eq,play_nil])
    obtain ⟨F,j,s,ex⟩ := d.choose_spec.1.next f l i
    obtain ⟨A,v,p,q,len⟩ := ih ex (s.forest f) ne
    exact ⟨A,j::v,.cons s p,q,by rw [List.length_cons,List.length_cons,len]⟩

theorem Generated.model (m : Generated M) (ne : M ≠ []) :
    ∃ G, G.Generated ∧ Exact G M := by
  obtain ⟨h,u,rfl⟩ := m
  obtain ⟨G,v,p,d,_⟩ := (Exact.seed h).follow (clique_forest _ _) ne
  exact ⟨G,⟨h,v,p⟩,d⟩

theorem Exact.generated (g : G.Generated) (d : Exact G M) : Generated M := by
  obtain ⟨h,u,p⟩ := g
  exact ⟨h,u,((Exact.seed h).path (clique_forest _ _) p).unique d⟩

theorem Exact.exists (g : G.Generated) : ∃ M, Generated M ∧ Exact G M := by
  obtain ⟨h,u,p⟩ := g
  exact ⟨_,⟨h,u,rfl⟩,(Exact.seed h).path (clique_forest _ _) p⟩

theorem Display.erase (d : Display G h M) (f : G.Forest) :
    play M (List.replicate (G.last+1) 0) = [] := by
  induction n : G.last generalizing G M h with
  | zero =>
    rw [List.replicate_succ,play_cons,d.last f n,play_nil]
  | succ k ih =>
    let B := G.truncate k
    have del : G.Native 0 B := .delete n.symm (truncate_initial _ (by omega))
    obtain ⟨a,w⟩ := d.native f del
    rw [List.replicate_succ,play_cons]
    exact ih w (del.forest f) rfl

end FiniteCopy.Matrix
