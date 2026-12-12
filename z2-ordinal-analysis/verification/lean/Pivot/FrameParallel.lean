import FrameLocal

/-! Moving witnesses between two views of the same lower worlds.
An identity family changes its ambient table, even though its
restriction to the worlds in question is unchanged. -/
namespace Frame

variable {L T : Type} [Places T]
  {J I : Sites L} {w u v : World L} {r : Route} {A B : L}
  {C D : Table L T} {W : T → Prop} {F H : Family L T} {g : Test T}
  {Q : Chunk T} {X : T}

structure Parallel (I J : Sites L) (C D : Table L T) (u : World L) : Prop where
  paths : ∀ ⦃v r⦄, @Path L I u r v → ∀ {w s}, @Path L I v s w ↔ @Path L J v s w
  same : ∀ ⦃v r⦄, @Path L I u r v → C v = D v

namespace Parallel

omit [Places T] in
theorem equiv (p : Parallel I J C D u) : @Path L I u r v ↔ @Path L J u r v :=
  p.paths (.start _)

omit [Places T] in
theorem symm (p : Parallel I J C D u) : Parallel J I D C u :=
  ⟨fun {_ _} a {_ _} => (p.paths (p.equiv.mpr a)).symm,
    fun {_ _} a => (p.same (p.equiv.mpr a)).symm⟩

omit [Places T] in
theorem after (p : Parallel I J C D u) (a : @Path L I u r w) :
    Parallel I J C D w :=
  ⟨fun {_ _} b => p.paths (a.combine b),fun {_ _} b => p.same (a.combine b)⟩

omit [Places T] in
theorem localView (e : Local I J B) (a : BelowEq I A B) (l : @WorldOK L I (A::u))
    (s : ∀ v, @WorldOK L I (A::v) → C (A::v) = D (A::v)) :
    Parallel I J C D (A::u) := by
  refine ⟨fun {_ _} b {_ _} => e.paths ((within_ok a l).path b),?_⟩
  intro v r p
  obtain ⟨v,rfl⟩ := p.first
  exact s v (p.ok l)

def Twin (I : Sites L) (u : World L) (F H : Family L T) :=
  F.gain = H.gain ∧ ∀ ⦃v r⦄, @Path L I u r v → F.read v = H.read v

theorem maps (p : Parallel I J C D u) (l : Twin I u F H)
    (m : @Witness L T I _ C u F g) : @Witness L T J _ D u H g := by
  refine @Maps.mk L T J _ _ _ _ _ (by rw [←l.1];exact m.ports) ?_
  intro v r z Y y
  have b := p.equiv.mpr z
  rw [←l.2 b] at y
  change D v _
  rw [←p.same b]
  exact m.persist b y

theorem positive (p : Parallel I J C D u) (f : @Admits L T I _ W C u F) (l : 0 < F.gain) :
    @Admits L T J _ W D u F := by
  have k : 0 < F.gain ∧ ∀ ⦃v r⦄, @Path L I u r v → Stable W (F.read v) := by
    rcases f.kind with e|b
    · subst F;exact False.elim (Nat.lt_irrefl _ l)
    exact b
  refine @Admits.mk L T J _ _ _ _ _ (fun {_ _} a => f.shape (p.equiv.mpr a)) ?_ ?_
    (.inr ⟨l,fun {_ _} a => k.2 (p.equiv.mpr a)⟩)
  · intro v r a w s b
    have z := p.equiv.mpr a
    exact f.forward z ((p.paths z).mpr b)
  intro v r a Y m n
  have z := p.equiv.mpr a
  obtain ⟨w,s,t,b,h,bad⟩ := f.separate z m n
  have m := z.combine b
  rw [p.same m] at bad
  exact ⟨_,_,_,(p.paths z).mp b,(p.after m).maps ⟨rfl,fun {_ _} _ => rfl⟩ h,bad⟩

theorem identity (p : Parallel I J C D u) (f : @Admits L T I _ W C u (.ident C)) :
    @Admits L T J _ W D u (.ident D) := by
  refine @Admits.mk L T J _ _ _ _ _ ?_ ?_ ?_ (.inl rfl)
  · intro v r a Y m
    have z := p.equiv.mpr a
    change D v Y at m
    rw [←p.same z] at m
    exact f.shape z m
  · intro v r a w s b Y m
    have z := p.equiv.mpr a
    have t := (p.paths z).mpr b
    change D v Y at m
    change D w _
    rw [←p.same z] at m
    rw [←p.same (z.combine t)]
    exact f.forward z t m
  intro v r _ Y _ bad
  exact ⟨_,_,_,@Path.start L J _,@Maps.mk L T J _ _ _ _ _ (.pass (Nat.le_refl _)) (fun {_ _} _ {_} h => h),bad⟩

theorem replace (p : Parallel I J C D u) (f : @Admits L T I _ W C u F) :
    ∃ H, @Admits L T J _ W D u H ∧ Twin I u F H := by
  rcases f.kind with rfl|⟨m,_⟩
  · exact ⟨_,p.identity f,rfl,p.same⟩
  exact ⟨_,p.positive f m,rfl,fun {_ _} _ => rfl⟩

theorem acts (p : Parallel I J C D u) (x : @Acts L T I _ W C u X) :
    @Acts L T J _ W D u X := by
  intro H a Y y
  obtain ⟨F,f,m⟩ := p.symm.replace a
  rw [m.2 (@Path.start L J _)] at y ⊢
  exact x f y

theorem cert (p : Parallel I J C D u) (x : @Certified L T I _ W C u Q) :
    @Certified L T J _ W D u Q := by
  obtain ⟨F,Y,g,f,y,w,e⟩ := x
  obtain ⟨H,h,m⟩ := p.replace f
  rw [m.2 (.start _)] at y
  exact ⟨_,_,_,h,y,p.maps m w,e⟩

end Parallel
end Frame
