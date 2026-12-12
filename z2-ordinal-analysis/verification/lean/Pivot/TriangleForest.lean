import TriangleLift
import PivotBudget

/-! On a forest a free step has a nonempty canonical simulation at
the original digit budget. No well-foundedness is used in the simulation. -/
namespace FiniteCopy.Graph

variable {G F B A H : Graph} {j x y h q r a t n : Nat} {u w : List Nat}

theorem Free.nativePath (s : G.Free q F) (f : G.Forest) (b : G.Height h) :
    ∃ l, G.Path l F ∧ l ≠ [] ∧ Within q l := by
  cases s with
  | drop sz d =>
    refine ⟨[0],Path.cons (.delete sz d) (.nil _),by simp,?_⟩
    intro i e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    exact e ▸ Nat.zero_le q
  | copy pos hit dig size same =>
    have p := f.route_path b pos hit dig (Nat.le_of_eq size)
    exact ⟨_,p.congr_right (route_ne _ _ _ _ _ _) same,route_ne _ _ _ _ _ _,
      prepare_within dig (Nat.le_refl _) _ _ _ _ _ _⟩

theorem Walk.nativePath (w : G.Walk u F) (f : G.Forest) (b : G.Height h) :
    ∃ l, G.Path l F ∧ u.length ≤ l.length := by
  induction w with
  | nil => exact ⟨[],.nil _,Nat.le_refl _⟩
  | cons s _ ih =>
    obtain ⟨v,p,ne,_⟩ := s.nativePath f b
    obtain ⟨z,a,t⟩ := ih (p.forest f) (p.height b)
    refine ⟨_,p.append a,?_⟩
    rw [List.length_append,List.length_cons]
    have := List.length_pos_iff.mpr ne
    omega

theorem shorter_iff (f : G.Forest) (b : G.Height h) :
    F.Shorter G ↔ G.Reaches F := by
  constructor
  · rintro ⟨u,w,ne⟩
    obtain ⟨l,p,d⟩ := w.nativePath f b
    exact ⟨_,p,List.length_pos_iff.mp (Nat.lt_of_lt_of_le (List.length_pos_iff.mpr ne) d)⟩
  rintro ⟨u,p,n⟩
  exact ⟨_,p.walk,n⟩

theorem Shorter.generated (s : F.Shorter G) (a : G.GeneratedAt h) :
    F.GeneratedAt h ∧ F.Below G := by
  have z := (shorter_iff a.forest a.height).mp s
  exact ⟨a.step z.choose_spec.1,z.below a.forest⟩

theorem shorter_compare (a : F.Generated) (z : G.Generated) :
    F.Shorter G ↔ F.Below G :=
  (shorter_iff z.forest z.choose_spec.height).trans (a.compare_iff z).symm

theorem Generated.accFree (a : G.Generated) : Acc Shorter G := by
  induction generated_wf.apply G with
  | intro G _ ih =>
    refine .intro _ ?_
    intro F s
    obtain ⟨z,d⟩ := s.generated a.choose_spec
    exact ih _ ⟨⟨_,z⟩,a,d⟩ ⟨_,z⟩

theorem clique_generated (h t : Nat) : (clique h t).Generated := by
  cases t with
  | succ t => exact ⟨h+1,_,seed_path h (Nat.zero_lt_succ _)⟩
  | zero =>
    have s : (seed h).Native 0 (clique h 0) := by
      refine .delete rfl ⟨Nat.zero_le _,?_⟩
      intro j x y yl
      have l : y ≤ 0 := yl
      exact ⟨fun e => (Nat.not_lt_of_ge (Nat.le_trans l (Nat.zero_le x)) e.lt).elim,
        fun e => (Nat.not_lt_of_ge (Nat.le_trans l (Nat.zero_le x)) e.lt).elim⟩
    exact ⟨h,[0],Path.cons s (.nil _)⟩

/-- Every finite-height ordered graph is accessible. The colors
of its edges need not form initial segments, forests or intervals. -/
theorem Height.free (b : G.Height h) : Acc Shorter G :=
  Subword.acc ⟨_,b.clique (Nat.le_refl _)⟩ (clique_generated h G.last).accFree

end FiniteCopy.Graph
