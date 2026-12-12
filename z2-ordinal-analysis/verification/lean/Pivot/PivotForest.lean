import PivotGraph

/-! Preservation of the graph axioms under an arbitrary pivot and truncation.
Only positivity of the pivot row and the pivot edge are required. -/
namespace FiniteCopy.Graph

variable {G : Graph} {a b x y z j k r t : Nat}

private theorem copy_zero (f : G.Forest) (pos : 0 < r) (pivot : G.Edge r a G.last)
    (xy : x < y) (yt : y ≤ t) : (G.copy a r t).Edge 0 x y := by
  have ab := pivot.lt
  by_cases loc : Local a G.last x y
  · exact (copy_local loc).mpr
      ⟨xy, yt, f.zero (loc.old_lt ab xy) (Nat.le_of_lt (old_lt ab y))⟩
  apply (copy_cross loc).mpr
  refine ⟨xy, yt, pos, f.zero (old_lt ab x) (Nat.le_refl _), ?_⟩
  exact f.over (f.down (Nat.le_of_lt pos) pivot)
    (f.zero (old_lt ab y) (Nat.le_refl _)) (old_ge (outside_right loc xy) _)

private theorem copy_down (f : G.Forest) (jk : j ≤ k)
    (edge : (G.copy a r t).Edge k x y) : (G.copy a r t).Edge j x y := by
  by_cases loc : Local a G.last x y
  · rw [copy_local loc] at edge ⊢
    exact ⟨edge.1, edge.2.1, f.down jk edge.2.2⟩
  rw [copy_cross loc] at edge ⊢
  obtain ⟨xy, yt, kr, top, right⟩ := edge
  exact ⟨xy, yt, Nat.lt_of_le_of_lt jk kr, f.down jk top, right.imp_right (f.down jk)⟩

private theorem copy_chain (f : G.Forest) (pivot : G.Edge r a G.last)
    (edge : (G.copy a r t).Edge j y z) (xy : x < y) :
    (G.copy a r t).Edge j x y ↔ (G.copy a r t).Edge j x z := by
  have yz := edge.lt
  have xz := Nat.lt_trans xy yz
  have zt : z ≤ t := edge.le_last
  have yt := Nat.le_trans (Nat.le_of_lt yz) zt
  have ab := pivot.lt
  by_cases lyz : Local a G.last y z
  · have syz := ((copy_local lyz).mp edge).2.2
    by_cases lxy : Local a G.last x y
    · simp only [copy_local lxy, copy_local (lxy.join lyz xy), xy, xz, yt, zt, true_and]
      exact f.chain syz (lxy.old_lt ab xy)
    have nxz : ¬ Local a G.last x z := fun l => lxy (l.split xy yz).1
    simp only [copy_cross lxy, copy_cross nxz, xy, xz, yt, zt, true_and]
    rw [f.over_iff syz (old_ge (outside_right lxy xy) _)]
  obtain ⟨_, _, jr, top, right⟩ := (copy_cross lyz).mp edge
  have left := f.over (f.down (Nat.le_of_lt jr) pivot) top (old_ge (outside_left lyz) _)
  by_cases xa : x < a
  · have sx : old a G.last x < a := by rw [old_fixed ab (by omega)]; exact xa
    simp only [copy_local (local_of_lt xa), xy, xz, yt, zt, true_and]
    exact (f.earlier left sx).trans (f.earlier right sx).symm
  have nxz : ¬ Local a G.last x z := by
    intro l
    exact (l.split xy yz).2.elim xa lyz
  by_cases lxy : Local a G.last x y
  · simp only [copy_local lxy, copy_cross nxz, xy, xz, yt, zt, jr, right, true_and, and_true]
    exact f.chain top (lxy.old_lt ab xy)
  simp only [copy_cross lxy, copy_cross nxz, xy, xz, yt, zt, jr, left, right]

private theorem copy_interval (f : G.Forest) (pivot : G.Edge r a G.last)
    (xz : (G.copy a r t).Edge (j+1) x z) (xy : x < y)
    (yz : (G.copy a r t).Edge j y z) : (G.copy a r t).Edge (j+1) x y := by
  have yzlt := yz.lt
  have yt : y ≤ t := Nat.le_trans (Nat.le_of_lt yzlt) yz.le_last
  have ab := pivot.lt
  by_cases lxz : Local a G.last x z
  · have lxy := (lxz.split xy yzlt).1
    have sxy := lxy.old_lt ab xy
    have sxz := ((copy_local lxz).mp xz).2.2
    refine (copy_local lxy).mpr ⟨xy, yt, ?_⟩
    by_cases lyz : Local a G.last y z
    · exact f.interval sxz sxy (((copy_local lyz).mp yz).2.2)
    obtain ⟨_, _, jr, top, right⟩ := (copy_cross lyz).mp yz
    have xa := (lxz.split xy yzlt).2.resolve_right lyz
    have sx : old a G.last x < a := by rw [old_fixed ab (by omega)]; exact xa
    have first : G.Edge (j+1) (old a G.last x) a := by
      rcases right with h|h
      · rw [h] at sxz
        exact sxz
      exact f.interval sxz sx h
    exact f.interval (f.trans first (f.down jr pivot)) sxy top
  obtain ⟨_, _, jr, top, right⟩ := (copy_cross lxz).mp xz
  by_cases lxy : Local a G.last x y
  · have nyz : ¬ Local a G.last y z := fun l => lxz (lxy.join l xy)
    have mid := ((copy_cross nyz).mp yz).2.2.2.1
    exact (copy_local lxy).mpr ⟨xy, yt, f.interval top (lxy.old_lt ab xy) mid⟩
  refine (copy_cross lxy).mpr ⟨xy, yt, jr, top, ?_⟩
  have ay := old_ge (outside_right lxy xy) G.last
  rcases Nat.eq_or_lt_of_le ay with h|lt
  · exact Or.inl h.symm
  right
  by_cases lyz : Local a G.last y z
  · have syz := ((copy_local lyz).mp yz).2.2
    rcases right with h|h
    · have sz := syz.lt
      omega
    exact f.interval h lt syz
  exact f.interval (f.down (Nat.le_of_lt jr) pivot) lt (((copy_cross lyz).mp yz).2.2.2.1)

/-- The entire copy, or any nonempty truncation, is a forest. -/
theorem Forest.copy (f : G.Forest) (pos : 0 < r) (pivot : G.Edge r a G.last)
    (t : Nat) : (G.copy a r t).Forest where
  zero := copy_zero f pos pivot
  down := copy_down f
  chain := copy_chain f pivot
  interval := copy_interval f pivot

end FiniteCopy.Graph
