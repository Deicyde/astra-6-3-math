import FrameProfile

/-! Closing a countably branching tree under all finite requests.
At a successor step the comparisons attached to a chosen answer are
with the external top. At the limit they restrict to comparisons
with the new label, in increasing order of the color. -/
namespace Frame.Profile
open FiniteCopy.Ranks
noncomputable section

def step (O : Observations Level h) (t : Tree) : Nat → Tree
  | 0 => t
  | i+1 => grow O (step O t i)

def closure (O : Observations Level h) (t : Tree) := Tree.node (step O t)

variable {h s : Nat} {t : Tree} {O : Observations Level h}
  {u e : World Level} {P : Spine (Piece h)} {J : Masks}

theorem step_lt (O : Observations Level h) (t : Tree) (i : Nat) :
    Level.tree (step O t i) ◁ .tree (closure O t) := Tree.child _ i

theorem start_lt (O : Observations Level h) (t : Tree) :
    Level.tree t ◁ .tree (closure O t) := step_lt O t 0

theorem locate {x : Level} (k : x ◁ .tree (closure O t)) :
    ∃ i, x ◁ .tree (step O t i) := by
  cases x with
  | top => exact False.elim k
  | tree v =>
    change v.Below (.node (step O t)) at k
    rw [Tree.Below] at k
    obtain ⟨i,rfl|m⟩ := k
    · exact ⟨i+1,previous _ _⟩
    exact ⟨_,m⟩

theorem locate_prefix (k : Above (.tree (closure O t)) u) :
    ∃ i, Above (.tree (step O t i)) u := by
  cases u with
  | nil => exact ⟨0,trivial⟩
  | cons A u => exact locate (x:=A) k

theorem samples (k : Above (.tree (closure O t)) u)
    (g : Request O (rows O) s .top u P J) :
    ∃ f, Recorded O u f P ∧ Above (.tree (closure O t)) (reach u f) ∧
      Uses h s (rows O) J f .top := by
  obtain ⟨i,a⟩ := locate_prefix k
  obtain ⟨e,b,m,y⟩ := g
  obtain ⟨f,⟨c,_,z⟩,p⟩ := growAnswer (O:=O) (q:=⟨s,u,P,J⟩) (e:=e)
    (t:=step O t i) a ⟨b,m,y⟩
  exact ⟨f,c,p.trans (step_lt O t (i+1)),z⟩

theorem complete (O : Observations Level h) (t : Tree) (s : Nat) :
    rows O s (.tree (closure O t)) .top := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    apply rows_iff.mpr
    refine ⟨trivial,?_⟩
    intro u P J a g
    obtain ⟨e,b,m,y⟩ := samples a g
    refine ⟨_,b,m,?_⟩
    intro i M x j l v k z
    exact rows_down (y i M x j l v k z) (b.precedes m x) trivial
      (fun r _ _ p => ih r (Nat.lt_trans p k))

end
end Frame.Profile
