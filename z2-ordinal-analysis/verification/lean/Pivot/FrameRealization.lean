import FrameAnchor
import FrameDiagonal

/-! The finite-pattern construction realizes every chain required
by the frame argument. Its labels are pure trees. This is an external
termination proof. The proof inside a comprehension fragment uses
coded trees and the separate complexity estimate. -/
namespace Frame.Profile
open FiniteCopy.Ranks
noncomputable section

abbrev Chain (O : Observations Level h) :=
  @Tower Level (policy O) h (rows O)

def Ready (O : Observations Level h) (w : World Level) :=
  ∀ ⦃i M⦄, AtPos w i M → ∀ j, rows O j M .top

variable {h : Nat} {O : Observations Level h} {w : World Level} {t : Tree}

theorem up (c : Chain O w) (r : Ready O w) (a : Above (.tree t) w) :
    Chain O (.tree (closure O t)::w) ∧ Ready O (.tree (closure O t)::w) := by
  have k := a.trans (show Sites.rel (Level.tree t) (.tree (closure O t)) from start_lt O t)
  constructor
  · refine @Tower.up _ (policy O) _ _ _ _ c (by rw [policy_above];exact k) ?_
    intro i M j x _ _
    have l : WorldOK w := by
      have u := x.lt
      have z := @Tower.ordered _ (policy O) _ _ _ c
      rw [switch_orderly (I:=policy O) (J:=source) rfl] at z
      exact ⟨List.length_pos_iff.mp (by omega),z⟩
    exact rows_down (r x j) (l.earlier k x) trivial (fun i _ _ _ => complete _ _ i)
  intro i M x j
  cases x with
  | here => exact complete _ _ j
  | prev z => exact r z j

theorem extend (c : Chain O w) (r : Ready O w) (a : Above (.tree t) w) (m : Nat) :
    ∃ e, e.length = m ∧ Chain O (reach w (.tree (closure O t)::e)) := by
  induction m generalizing w t with
  | zero => exact ⟨[],rfl,(up c r a).1⟩
  | succ m ih =>
    obtain ⟨x,y⟩ := up c r a
    let v := Tree.node (fun _ => closure O t)
    have z : Above (.tree v) (.tree (closure O t)::w) :=
      show (closure O t).Below v from ⟨0,.inl rfl⟩
    obtain ⟨e,l,b⟩ := ih x y z
    exact ⟨.tree (closure O v)::e,by rw [List.length_cons,l],b⟩

theorem supply (O : Observations Level h) (m : Nat) :
    ∃ A e, e.length = m ∧ Chain O (reach [] (A::e)) := by
  have c : Chain O [] := @Tower.nil _ (policy O) _ _
  have r : Ready O [] := by intro i M x;cases x
  obtain ⟨e,l,b⟩ := extend c r (t:=.tip) trivial m
  exact ⟨_,_,l,b⟩

theorem diagonal (h m : Nat) :
    (Panel.view h (FiniteCopy.Graph.clique (h+2) m)).Win := by
  obtain ⟨A,e,l,c⟩ := supply (records Level h) m
  subst m
  exact @Tower.diagonal _ (policy (records Level h)) _ _ _ _ _ c
    (chart_eqn _) (policy_mirrors h) (policy_coherent _)

end
end Frame.Profile
