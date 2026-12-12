import FrameParallel

namespace Frame

/-! A certificate at endpoint A depends only on the insertion
permissions at A and its predecessors. -/
variable {L T : Type} [Places T] {J I : Sites L} {B A : L}
  {u w : World L} {C D : Table L T} {W : T → Prop} {X : T}

def SameEarlier (I : Sites L) (C D : Table L T) (A : L) :=
  ∀ ⦃M⦄, I.rel M A → ∀ v, @WorldOK L I (M::v) → C (M::v) = D (M::v)

omit [Places T] in
theorem SameEarlier.rev (z : SameEarlier I C D A) (r : I.rel = J.rel) : SameEarlier J D C A := by
  intro M l v o
  rw [←r] at l
  rw [←switch_ok r] at o
  exact (z l v o).symm

theorem Local.member (e : Local I J A) (c : @System L T I _ W C) (d : @System L T J _ W D)
    (t : SameEarlier I C D A) (l : @WorldOK L I (A::w)) (x : C (A::w) X) : D (A::w) X := by
  have l' : @WorldOK L J (A::w) := by rw [←switch_ok e.order];exact l
  obtain ⟨n,p⟩ := (c.eqn l X).mp x
  apply (@System.eqn L T J _ _ _ d _ l' X).mpr
  refine ⟨n,?_⟩
  intro v r q
  have h := (e.paths (within_ok (.inl rfl) l)).mpr q
  obtain ⟨v,rfl⟩ := h.first
  have g := p h
  refine @Meets.mk L T J _ _ _ _ _ g.base ?_
  intro M u eq b
  cases eq
  cases v with
  | nil => exact False.elim (b rfl)
  | cons B v =>
    have ok := h.ok l
    have u := ok.before
    exact (Parallel.localView e (.inr u) (ok.tail b) (t u)).acts (g.plus rfl b)

theorem Local.same (e : Local I J A) (c : @System L T I _ W C) (d : @System L T J _ W D)
    (l : @WorldOK L I (A::w)) : C (A::w) = D (A::w) := by
  induction A using I.wf.induction generalizing w with
  | h A ih =>
    have t : SameEarlier I C D A := by
      intro B r v o
      exact ih B r (e.narrow (.inr r)) o
    have l' : @WorldOK L J (A::w) := by rw [←switch_ok e.order];exact l
    funext X;apply propext
    exact ⟨e.member c d t l,e.symm.member d c (t.rev e.order) l'⟩

theorem Local.certificate (e : Local I J A)
    (c : @System L T I _ W C) (d : @System L T J _ W D)
    (l : @WorldOK L I (A::w)) (Q : Chunk T) :
    @Certified L T I _ W C (A::w) Q ↔ @Certified L T J _ W D (A::w) Q := by
  have p := Parallel.localView e (.inl rfl) l (fun _ ok => e.same c d ok)
  exact ⟨p.cert,p.symm.cert⟩

end Frame
