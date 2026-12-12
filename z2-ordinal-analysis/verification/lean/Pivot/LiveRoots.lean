import Init

/-! The numerical part of the live-root obstruction.
A block has reverse order on Nat. Its live part is an initial
numerical interval ending at the sole successful time, or empty. -/
namespace SignedRoots

structure Root where
  program : Nat
  index : Nat
  deriving Repr, DecidableEq

def Root.next (x : Root) : Root := ⟨x.program,x.index+1⟩

def Before (x y : Root) : Prop :=
  x.program < y.program ∨ x.program = y.program ∧ y.index < x.index

theorem next_before (x : Root) : Before x.next x := .inr ⟨rfl,Nat.lt_succ_self _⟩

abbrev Test := Nat → Nat → Bool

def Unique (E : Test) := ∀ e i j, E e i = true → E e j = true → i = j

def Visible (E : Test) (x : Root) :=
  ∃ t, E x.program t = true ∧ x.index ≤ t

def LiveBefore (P : Root → Prop) (x y : Root) := Before x y ∧ P x ∧ P y

variable {E : Test}

theorem visible_accessible (u : Unique E) (e i t : Nat)
    (h : E e t = true) (_b : i ≤ t) :
    Acc (LiveBefore (Visible E)) ⟨e,i⟩ := by
  constructor
  rintro ⟨d,j⟩ ⟨s,⟨v,hv,bv⟩,_⟩
  change d < e ∨ d = e ∧ i < j at s
  change E d v = true at hv
  change j ≤ v at bv
  rcases s with s|⟨eq,s⟩
  · exact visible_accessible u d j v hv bv
  subst d
  have a := u _ _ _ h hv
  subst v
  exact visible_accessible u _ j t h bv
termination_by (e,t-i)
decreasing_by
  · exact Prod.Lex.left _ _ s
  · exact Prod.Lex.right _ (by omega)

theorem visible_wf (u : Unique E) : WellFounded (LiveBefore (Visible E)) := by
  constructor
  rintro ⟨e,i⟩
  constructor
  rintro ⟨d,j⟩ ⟨_,⟨v,hv,bv⟩,_⟩
  exact visible_accessible u d j v hv bv

/-- If a root embedding carries visible roots into live roots of
a target, the inverse image of the live roots is well ordered. -/
theorem preimage_wf {Y : Type} {lt : Y → Y → Prop} {P : Y → Prop}
    (w : WellFounded (fun x y => lt x y ∧ P x ∧ P y))
    (f : Root → Y) (preserve : ∀ x y, Before x y → lt (f x) (f y)) :
    WellFounded (LiveBefore (fun x => P (f x))) := by
  apply Subrelation.wf _ (InvImage.wf f w)
  rintro x y ⟨h,p,q⟩
  exact ⟨preserve _ _ h,p,q⟩

end SignedRoots

#print axioms SignedRoots.visible_wf
#print axioms SignedRoots.preimage_wf
