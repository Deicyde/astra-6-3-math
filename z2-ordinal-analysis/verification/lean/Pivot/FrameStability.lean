import FrameGround
import FrameMaps

/-! The bottom-color induction. Suffixes may be empty or have several
roots. At the point of a copy all siblings are grafted at the same
vertex, so the iteration in 'siblings' is left associated. -/
namespace Frame
open Places

variable {L T K : Type} [Sites L] [Places T]

def siblings (Y X : T) : Nat → T
  | 0 => Y
  | i+1 => siblings Y X i ⋈ X

/-- Finite identities and well-founded induction available for the
underlying game. 'step' uses the fact that every child either changes
the suffix alone or replaces the last branch by identical siblings. -/
structure Bottom (W : T → Prop) (K : Type) where
  smaller : K → K → Prop
  push : T → K → T
  shape : ∀ X k, ar (push X k) = ar X
  commute : ∀ X k p, p.pos ≤ ar X → ins p (push X k) = push (ins p X) k
  ground : ∀ ⦃Z⦄, ar Z = 0 → W Z → ∃ k, Acc smaller k ∧ ∀ X, X ⋈ Z = push X k
  root : ∀ ⦃X k⦄, ar X = 0 → W X → Acc smaller k → W (push X k)
  step : ∀ ⦃X Y t k⦄, ar X ≤ ar Y + 1 → Op (ar Y) 0 t → W (t.use (Y ⋈ X)) →
    (∀ j, smaller j k → ∀ i, W (t.use (siblings Y (push X j) (i+1)))) →
    W (t.use (Y ⋈ push X k))

variable {W : T → Prop} {C : Table L T} {F : Family L T}
  {X Y : T} {u w v : World L} {k : K} {a : Nat} {r : Route}

theorem Bottom.carry (b : Bottom W K) (k : K) (l : a ≤ ar X) (h : Fits a r) :
    run r (b.push X k) = b.push (run r X) k := by
  induction r generalizing a X with
  | nil => rfl
  | cons p r ih =>
    rw [Fits] at h
    have z := Nat.le_trans h.1 l
    rw [run,b.commute _ _ _ z,run]
    exact ih (by rw [ar_ins _ _ z];omega) h.2

theorem Acts.iterate (a : Acts W C u X) (f : Admits W C u F) (y : F.read u Y) (i : Nat) :
    F.read u (siblings Y X i) := by
  induction i with
  | zero => exact y
  | succ _ ih => exact a f ih

theorem System.push (d : System W C) (b : Bottom W K) (acc : Acc b.smaller k)
    (l : WorldOK w) (x : C w X) : C w (b.push X k) := by
  induction acc with
  | intro k lt ih =>
    have m := d.shape l x
    apply (d.eqn l _).mpr
    refine ⟨by rw [b.shape,m],?_⟩
    intro v r h
    rw [b.carry _ (Nat.le_of_eq m.symm) h.fits]
    have ok := h.ok l
    have p := d.forward l h x
    have o := d.shape ok p
    constructor
    · intro zero
      exact b.root (o.trans zero) ((d.now ok p).base zero) (.intro _ lt)
    intro B u eq n F f Y y
    subst v
    have low := ok.tail n
    have sy := f.arity y
    have su := low.len
    have g := d.familyGround f low
    apply g.all (by rw [ar_graft,sy])
    intro t a sat
    rw [←sy] at a
    apply b.step _ a (sat (d.apply ok n p f y))
    · intro j i q
      have rj := d.forward l h (ih j i)
      rw [b.carry _ (Nat.le_of_eq m.symm) h.fits] at rj
      exact sat ((d.apply ok n rj).iterate f y (q+1))
    rw [depth_cons] at o;omega

theorem System.sealed (d : System W C) (b : Bottom W K) : Sealed W C := by
  intro w l X Z x m z
  obtain ⟨k,acc,h⟩ := b.ground m z
  rw [h X]
  exact d.push b acc l x

end Frame
