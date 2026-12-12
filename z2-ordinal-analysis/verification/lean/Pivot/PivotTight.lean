import PivotBM4

/-! The trim selects precisely the least possible number of rows. -/
namespace FiniteCopy.Matrix
open Graph YesMetaZFC.BMS

def Exact (G : Graph) (M : BMSArray) :=
  ∃ h, Display G h M ∧ ∀ k, G.Height k → h ≤ k

variable {G F : Graph} {M N : BMSArray} {x y n h k : Nat}

theorem support_bound (c : List Nat) (k : Nat)
    (small : ∀ j v, c[j]? = some v → v ≠ 0 → j < k) :
    supportHeight c ≤ k := by
  induction c generalizing k with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    have tail : supportHeight vs ≤ k-1 :=
      ih _ (fun j x e ne => by have := small (j+1) x e ne; omega)
    rw [supportHeight_cons_l]
    split
    · split
      · exact Nat.zero_le _
      next hv => exact small 0 v rfl (fun e => hv (by simp [e]))
    omega

theorem Display.minimal (m : Display G h M) (k : Nat) (ht : G.Height k) : trimHeight M ≤ k := by
  have bound : ∀ c ∈ M, supportHeight c ≤ k := by
    intro c mem
    obtain ⟨i,e⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp e
    rw [m.width] at lt
    obtain ⟨z,p,len,val⟩ := m.read i (Nat.le_of_lt_succ lt)
    rw [p] at e
    cases e
    apply support_bound
    intro j v eq ne
    obtain ⟨jl,_⟩ := List.getElem?_eq_some_iff.mp eq
    rw [len] at jl
    rw [val j jl] at eq
    cases eq
    obtain ⟨_,edge⟩ := depth_pos.mp (Nat.pos_of_ne_zero ne)
    exact ht edge
  suffices ∀ (u : BMSArray) (n : Nat), n ≤ k → (∀ c ∈ u, supportHeight c ≤ k) →
      u.foldl (fun a z => max a (supportHeight z)) n ≤ k
    from this M 0 (Nat.zero_le _) bound
  intro u
  induction u with
  | nil => exact fun _ e _ => e
  | cons c u ih =>
    intro n l b
    exact ih _ (Nat.max_le.mpr ⟨l,b _ List.mem_cons_self⟩)
      (fun a m => b _ (List.mem_cons_of_mem _ m))

theorem Display.tight (m : Display G h M) : Exact G (trimZeroRows M) :=
  ⟨_,m.trim,m.minimal⟩

theorem Exact.shows (d : Exact G M) : Shows G M := ⟨_,d.choose_spec.1⟩

theorem Exact.seed (h : Nat) : Exact (Graph.seed h) (YesMetaZFC.BMS.seed h) :=
  ⟨h,seed_display h,fun _ ht => ht (clique_edge.mpr
    (show 0 < 1 ∧ 1 ≤ 1 ∧ h ≤ h from ⟨by decide,by decide,Nat.le_refl _⟩))⟩

theorem Exact.change (d : Exact G M) (eq : F.Same G) : Exact F M := by
  obtain ⟨a,v,m⟩ := d
  exact ⟨a,v.change eq,fun k ht => m k (eq.symm.initial.height ht)⟩

theorem Display.unique (m : Display G h M) (n : Display G h N) : M = N := by
  apply List.ext_getElem?
  intro i
  by_cases l : i ≤ G.last
  · obtain ⟨x,xi,xl,xv⟩ := m.read _ l
    obtain ⟨y,yi,yl,yv⟩ := n.read _ l
    rw [xi,yi]
    apply congrArg some
    apply List.ext_getElem?
    intro j
    by_cases jh : j < h
    · rw [xv j jh,yv j jh]
    rw [List.getElem?_eq_none (by rw [xl];omega),List.getElem?_eq_none (by rw [yl];omega)]
  rw [List.getElem?_eq_none (by rw [m.width];omega),
    List.getElem?_eq_none (by rw [n.width];omega)]

theorem Exact.unique (m : Exact G M) (n : Exact G N) : M = N := by
  obtain ⟨h,d,a⟩ := m
  obtain ⟨k,e,b⟩ := n
  have eq := Nat.le_antisymm (a _ e.colors) (b _ d.colors)
  subst k
  exact d.unique e

theorem Display.native_exact (d : Display G h M) (f : G.Forest) (step : G.Native n F) :
    Exact F (expand M n) := by
  have raw : Display F h (expandRaw M n) := by
    cases step with
    | expand top _ sz eq => exact (d.positive f top sz).change eq
    | delete sz sub => exact d.delete f sz sub
  exact raw.tight

theorem Exact.path {u : List Nat} (d : Exact G M) (f : G.Forest) (p : G.Path u F) :
    Exact F (play M u) := by
  induction p generalizing M with
  | nil => exact d
  | cons n _ ih => exact ih (d.choose_spec.1.native_exact f n) (n.forest f)

end FiniteCopy.Matrix
