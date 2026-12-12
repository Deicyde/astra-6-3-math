import PivotCoordinate
import BM4Reference

/-! Correspondence with the unmodified upstream 'YesMetaZFC.BMS' arrays.
All physical rows are shifted by one, as row zero of the graph expresses
the order of its vertices. -/
namespace FiniteCopy.Matrix
open Graph YesMetaZFC.BMS

def Column (G : Graph) (h y : Nat) (c : List Nat) :=
  c.length = h ∧ ∀ j, j < h → c[j]? = some (G.depth (j+1) y)

structure Display (G : Graph) (h : Nat) (M : BMSArray) : Prop where
  colors : G.Height h
  width : M.length = G.last+1
  read : ∀ y, y ≤ G.last → ∃ c, M[y]? = some c ∧ Column G h y c

def Shows (G : Graph) (M : BMSArray) := ∃ h, Display G h M

variable {A B G : Graph} {M : BMSArray} {h j k t y x a : Nat} {c : List Nat}

theorem Display.entry (d : Display G h M) (l : y ≤ G.last) (jh : j < h) :
    entry? M y j = some (G.depth (j+1) y) := by
  obtain ⟨c,e,p⟩ := d.read _ l
  rw [entry?,e]
  exact p.2 j jh

theorem Display.change (d : Display B h M) (q : A.Same B) : Display A h M := by
  refine ⟨q.initial.height d.colors,d.width.trans (by rw [q.last]),?_⟩
  intro y l
  rw [q.last] at l
  obtain ⟨c,e,p⟩ := d.read _ l
  exact ⟨c,e,p.1,fun j lt => by rw [q.depth]; exact p.2 j lt⟩

theorem Shows.change (d : Shows B M) (q : A.Same B) : Shows A M := by
  obtain ⟨h,w⟩ := d
  exact ⟨h,w.change q⟩

theorem Display.initial (d : Display B h M) (p : A.Initial B) :
    Display A h (M.take (A.last+1)) := by
  refine ⟨p.height d.colors, ?_,?_⟩
  · rw [List.length_take,d.width,Nat.min_eq_left (Nat.succ_le_succ p.length)]
  intro y l
  obtain ⟨c,e,w⟩ := d.read y (Nat.le_trans l p.length)
  refine ⟨c,?_,w.1,fun j lt => ?_⟩
  · rw [List.getElem?_take,if_pos (Nat.lt_succ_of_le l),e]
  rw [depth_eq (G := A) (F := B) (fun _ => p.agree _ _ _ l)]
  exact w.2 j lt

theorem supports (M : BMSArray) (n : Nat) (c : List Nat) (m : c ∈ M) :
    supportHeight c ≤ M.foldl (fun a z => max a (supportHeight z)) n := by
  have lower : ∀ (N : BMSArray) (k : Nat), k ≤ N.foldl (fun a z => max a (supportHeight z)) k := by
    intro N
    induction N with
    | nil => exact fun _ => Nat.le_refl _
    | cons u us ih => exact fun k => Nat.le_trans (Nat.le_max_left _ _) (ih _)
  induction M generalizing n with
  | nil => exact (List.not_mem_nil m).elim
  | cons a M ih =>
    rcases List.mem_cons.mp m with rfl|mem
    · exact Nat.le_trans (Nat.le_max_right _ _) (lower _ _)
    exact ih _ mem

theorem support_le (d : Display G h M) : trimHeight M ≤ h := by
  have bound : ∀ c ∈ M, supportHeight c ≤ h := by
    intro c mem
    obtain ⟨i,e⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp e
    have wi := d.width
    obtain ⟨u,q,p⟩ := d.read i (by omega)
    rw [q] at e
    cases e
    exact Nat.le_trans (supportHeight_le_length _) (Nat.le_of_eq p.1)
  suffices ∀ (u : BMSArray) (n : Nat), n ≤ h → (∀ c ∈ u, supportHeight c ≤ h) →
      u.foldl (fun a z => max a (supportHeight z)) n ≤ h
    from this M 0 (Nat.zero_le _) bound
  intro u
  induction u with
  | nil => exact fun _ e _ => e
  | cons c u ih =>
    intro n l b
    exact ih _ (Nat.max_le.mpr ⟨l,b _ List.mem_cons_self⟩)
      (fun a m => b _ (List.mem_cons_of_mem _ m))

theorem Display.trim (d : Display G h M) : Display G (trimHeight M) (trimZeroRows M) := by
  have l := support_le d
  refine ⟨?_,by rw [trimZeroRows,List.length_map,d.width],?_⟩
  · intro j x y hit
    cases j with
    | zero => exact Nat.zero_le _
    | succ j =>
      have jh := d.colors hit
      obtain ⟨c,e,p⟩ := d.read y hit.le_last
      have m := List.mem_iff_getElem?.mpr ⟨_,e⟩
      exact Nat.le_trans (row_lt_supportHeight_of_getElem?_eq_some _ j _
        (p.2 j jh) (Nat.ne_of_gt (depth_pos.mpr ⟨_,hit⟩))) (supports M 0 c m)
  intro y le
  obtain ⟨c,e,p⟩ := d.read y le
  refine ⟨c.take (trimHeight M),by rw [trimZeroRows,List.getElem?_map,e]; rfl,?_,?_⟩
  · rw [List.length_take,p.1,Nat.min_eq_left l]
  intro j lt
  rw [List.getElem?_take,if_pos lt,p.2 j (Nat.lt_of_lt_of_le lt l)]

theorem seed_display (h : Nat) :
    Display (Graph.seed h) h (YesMetaZFC.BMS.seed h) := by
  refine ⟨clique_height h 1,rfl,?_⟩
  intro y le
  change y ≤ 1 at le
  rcases Nat.eq_or_lt_of_le le with rfl|lt
  · refine ⟨List.replicate h 1,rfl, List.length_replicate,?_⟩
    intro j l
    have eq : (Graph.seed h).depth (j+1) 1 = 1 := by
      have q : (Graph.seed h).Edge (j+1) 0 1 :=
        clique_edge.mpr ⟨by decide,Nat.le_refl _,l⟩
      rw [depth,tally,if_pos q]; rfl
    rw [eq,List.getElem?_replicate,if_pos l]
  rw [show y = 0 from by omega]
  refine ⟨List.replicate h 0,rfl,List.length_replicate,?_⟩
  intro j l
  rw [List.getElem?_replicate,if_pos l]
  rfl

end FiniteCopy.Matrix
