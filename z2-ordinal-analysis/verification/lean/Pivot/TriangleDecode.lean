import TriangleInteger

/-! The integer rules present precisely the free game on nested
edge sets. No graph assumptions are imposed on the integer entries. -/
namespace FiniteCopy.Triangle

variable {A B C : Triangle} {G F : Graph} {x y j k a q h b : Nat} {u : List Nat}

theorem decode_step (z : A.view.Same G) (m : G.Free q F) :
    ∃ C, A.Move q C ∧ C.view.Same F := by
  have eq : A.last = G.last := z.last
  cases m with
  | drop sz first =>
    have p : 0 < A.last := by omega
    have t : A.drop.view.last + 1 = A.view.last := show A.last-1+1=A.last by omega
    have l : F.last+1=A.view.last := sz.trans z.last.symm
    have c : A.drop.view.Initial A.view := Graph.truncate_initial A.view (Nat.sub_le _ 1)
    refine ⟨_,.del p,⟨by omega,?_⟩⟩
    intro r i j
    by_cases u : j ≤ F.last
    · exact ((c.agree r i j (by omega)).trans (z.edges r i j)).trans (first.agree r i j u).symm
    exact ⟨fun e => (u (Nat.le_trans e.le_last (by omega))).elim,fun e => (u e.le_last).elim⟩
  | copy pos hit dig sz same =>
    rename_i a r
    cases r with
    | zero => omega
    | succ k =>
      have he := edge.mp ((z.edges _ _ _).mpr hit)
      have d : k < A.cell a A.last := by rw [eq];exact he.2.2
      have p : a < A.last := by rw [eq];exact hit.lt
      have endpt : (A.repeatAt a k q).last = F.last := by
        rw [repeatAt]; dsimp only
        rw [eq]; omega
      have v := view_repeat p k q
      rw [endpt] at v
      exact ⟨_,.copy p d dig,v.trans ((z.copy _ _ _).trans same.symm)⟩

theorem decode_walk (z : A.view.Same G) (m : G.Walk u F) :
    ∃ C, A.Play u C ∧ C.view.Same F := by
  induction m generalizing A with
  | nil => exact ⟨_,.nil _,z⟩
  | cons d _ ih =>
    obtain ⟨C,e,v⟩ := decode_step z d
    obtain ⟨B,l,p⟩ := ih v
    exact ⟨_,.cons e l,p⟩

def peak (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => max (peak g n) (g n)

theorem peak_iff (g : Nat → Nat) (n h : Nat) :
    peak g n ≤ h ↔ ∀ i, i < n → g i ≤ h := by
  induction n with
  | zero => simp [peak]
  | succ n ih =>
    rw [peak,Nat.max_le,ih]
    constructor
    · rintro ⟨p,z⟩ i l
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|r
      · exact z
      exact p i r
    exact fun d => ⟨fun i l => d i (Nat.lt_succ_of_lt l),d n (Nat.lt_succ_self _)⟩

def height (A : Triangle) : Nat :=
  peak (fun y => peak (fun x => A.cell x y) y) (A.last+1)

theorem height_iff : A.height ≤ h ↔ A.Height h := by
  rw [height,peak_iff]
  constructor
  · intro d x y l r
    exact (peak_iff _ _ _).mp (d y (Nat.lt_succ_of_le r)) x l
  intro d y l
  exact (peak_iff _ _ _).mpr (fun _ z => d z (Nat.le_of_lt_succ l))

theorem height_bound (A : Triangle) : A.Height A.height := height_iff.mp (Nat.le_refl _)

theorem maximal (p : 0 < A.height) : A.AtLeast A.height := by
  apply Classical.byContradiction
  intro no
  have u : A.Height (A.height-1) := by
    intro x y l r
    have : ¬ A.height ≤ A.cell x y := fun v => no ⟨x,y,l,r,v⟩
    omega
  have := height_iff.mpr u
  omega

theorem height_of_pair (l : x < y) (v : y ≤ A.last) : A.cell x y ≤ A.height :=
  (height_bound _) l v

theorem drop_le (A : Triangle) : A.drop.height ≤ A.height :=
  height_iff.mpr (fun _ _ l r => height_of_pair l (Nat.le_trans r (Nat.sub_le _ _)))

theorem uniform_height (h b : Nat) : (uniform h (b+1)).height = h := by
  have e := height_of_pair (A:=uniform h (b+1)) (x:=0) (y:=1) (by decide)
    (Nat.succ_le_succ (Nat.zero_le b))
  exact Nat.le_antisymm (height_iff.mpr (fun _ _ _ _ => Nat.le_refl _)) e

end FiniteCopy.Triangle
