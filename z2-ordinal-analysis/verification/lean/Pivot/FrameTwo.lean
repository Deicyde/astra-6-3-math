import FrameDiagonal

/-! The two-row case has no higher colors. Take natural labels
and forbid every insertion between labels. The reflection premise
becomes vacuous. -/
namespace Frame

local instance discrete : Sites Nat where
  rel := Nat.lt
  trans := Nat.lt_trans
  wf := Nat.lt_wfRel.wf
  permit := fun _ _ _ => False

def off : Levels Nat := fun _ _ _ => False

theorem off_coherent : Coherent 0 off :=
  ⟨fun {_ _ _ _} e => False.elim e,fun {_ _ _ _} e => False.elim e⟩

theorem off_mirrors (C : Table Nat (Piece 0)) : Mirrors off C :=
  fun {_ _ _ _ _ _ _} _ _ g => False.elim g

theorem two_supply (w : World Nat) (t : Tower 0 off w) (a : Above k w) (m : Nat) :
    ∃ e : List Nat, e.length = m ∧ Tower 0 off (reach w (k::e)) := by
  induction m generalizing w k with
  | zero => exact ⟨[],rfl,.up t a (by intros;omega)⟩
  | succ m ih =>
    have z := Tower.up (A:=k) t a (by intros;omega)
    obtain ⟨f,r,g⟩ := ih (k:=k+1) _ z (show k < k+1 by omega)
    exact ⟨(k+1)::f,by rw [List.length_cons,r],g⟩

theorem two_rows (m : Nat) : (Panel.view 0 (FiniteCopy.Graph.clique 2 m)).Win := by
  obtain ⟨e,u,v⟩ := two_supply [] .nil (k:=0) trivial m
  rw [←u]
  exact v.fromReflection off_coherent (off_mirrors _)

end Frame
