import FrameOpen

/-! Exposing a failure. A suffix starts at a specified point of the
chain. Its tip can be any collection of terms obeying shape and
transport. No postulate concerning successful tips is used here. -/
namespace Frame
open Sites Places

variable {L T : Type} [Sites L] [Places T]

structure Tips (D : Table L T) : Prop where
  shape : ∀ ⦃w⦄, WorldOK w → ∀ ⦃X⦄, D w X → ar X = depth w
  move : ∀ ⦃w r v⦄, WorldOK w → Path w r v → ∀ ⦃X⦄, D w X → D v (run r X)

inductive Suffix (W : T → Prop) (C D : Table L T) : World L → T → Prop where
  | tip {w X} (l : WorldOK w) (d : D w X) : Suffix W C D w X
  | next {w X B Q} (n : w ≠ []) (c : Certified W C w Q) (s : Suffix W C D (B::w) X) :
      Suffix W C D w (Q.fill X)

def Finishes (W : T → Prop) (C D : Table L T) :=
  ∀ ⦃A X⦄, Suffix W C D [A] X → W X

variable {W : T → Prop} {C D : Table L T} {F : Family L T} {X Y Z : T}
  {A B : L} {Q : Chunk T} {u v w : World L} {r s : Route}

theorem Suffix.ok (s : Suffix W C D w X) : WorldOK w := by
  induction s with
  | tip l => exact l
  | next n _ _ h => exact h.tail n

theorem Suffix.shape (s : Suffix W C D w X) (d : Tips D) : ar X = depth w := by
  cases s with
  | tip l x => exact d.shape l x
  | next _ c => exact c.rises.fill _

theorem Suffix.move (s : Suffix W C D w X) (d : Tips D) (p : Path w r v) :
    Suffix W C D v (run r X) := by
  induction s generalizing v with
  | tip l x => exact .tip (p.ok l) (d.move l p x)
  | @next w X B Q n c g ih =>
    have l := g.ok.tail n
    have size := g.shape d
    rw [depth_cons,l.len] at size
    rw [c.rises.run_fill p.fits size]
    exact .next (p.ok l).1 (c.move p) (ih (p.lift B))

/-- The contrapositive of exposure, by induction on the current
endpoint. Only one failed family test is needed at each step. -/
theorem System.suffix (d : System W C) (t : Tips D) (f : Finishes W C D)
    (s : Suffix W C D (B::u) X) : C (B::u) X := by
  induction B using (Sites.wf (L:=L)).induction generalizing u X with
  | h B ih =>
    apply (d.eqn s.ok X).mpr
    refine ⟨s.shape t,?_⟩
    intro v r p
    obtain ⟨v,rfl⟩ := p.first
    have g := s.move t p
    constructor
    · intro j
      rw [depth_cons] at j
      obtain rfl := List.length_eq_zero_iff.mp j
      exact f g
    intro E w eq ne F a Y y
    cases eq
    cases v with
    | nil => exact False.elim (ne rfl)
    | cons A v =>
      apply Classical.byContradiction
      intro n
      have z := g.shape t
      rw [depth_cons,(g.ok.tail ne).len] at z
      obtain ⟨w,q,Q,e,c,bad⟩ := a.expose y z n
      obtain ⟨w,rfl⟩ := e.first
      exact bad (ih A g.ok.before (.next (by simp) c (g.move t (e.lift B))))

theorem System.toTips (d : System W C) (t : Tips D) (f : Finishes W C D)
    (l : WorldOK w) (x : D w X) : C w X := by
  cases w with
  | nil => exact False.elim (l.1 rfl)
  | cons => exact d.suffix t f (.tip l x)

theorem System.exposure (d : System W C) (t : Tips D)
    (l : WorldOK w) (x : D w X) (n : ¬C w X) :
    ∃ A Y, Suffix W C D [A] Y ∧ ¬W Y := by
  apply Classical.byContradiction
  intro no
  exact n (d.toTips t (fun {_ _} g => Classical.byContradiction fun b => no ⟨_,_,g,b⟩) l x)

end Frame
