import FrameSeparate

/-! Families and their separating tests. The definition of admissible
families treats the identity separately only for the closure condition.
A table is required to satisfy its local equations at orderly worlds.
The existence of the table inside coded models is a separate issue. -/
namespace Frame
open Places Sites

abbrev Table (L T : Type) := World L → T → Prop
structure Family (L T : Type) where
  gain : Nat
  read : Table L T

variable {L T : Type} [Sites L] [Places T]
  {w v u y z e f : World L} {r s q : Route} {A B : L}
  {W : T → Prop} {C : Table L T} {F H : Family L T}
  {X Y Z : T} {t g : Test T}

def Family.ident (C : Table L T) : Family L T := ⟨0,C⟩
def Family.pull (e : World L) (F : Family L T) : Family L T :=
  ⟨e.length+F.gain,fun v => F.read (e++v)⟩

omit [Sites L] [Places T] in
@[simp] theorem Family.pull_nil (F : Family L T) : F.pull [] = F := by
  simp [Family.pull]

structure Maps (w : World L) (F H : Family L T) (t : Test T) : Prop where
  ports : Ports (depth w) (depth w+F.gain) (depth w+H.gain) t
  persist : ∀ ⦃v r⦄, Path w r v → ∀ ⦃Z⦄, F.read v Z → H.read v ((t.carry r).use Z)

abbrev Witness (C : Table L T) (w : World L) (F : Family L T) (t : Test T) :=
  Maps w F (.ident C) t

def Stable (W S : T → Prop) : Prop :=
  ∀ ⦃Y Z⦄, S Y → ar Z = 0 → W Z → S (Y ⋈ Z)

structure Admits (W : T → Prop) (C : Table L T) (u : World L)
    (F : Family L T) : Prop where
  shape : ∀ ⦃w r⦄, Path u r w → ∀ ⦃Y⦄, F.read w Y → ar Y = depth w + F.gain
  forward : ∀ ⦃w r⦄, Path u r w → ∀ ⦃v s⦄, Path w s v →
    ∀ ⦃Y⦄, F.read w Y → F.read v (run s Y)
  separate : ∀ ⦃w r⦄, Path u r w → ∀ ⦃Y⦄,
    ar Y = depth w + F.gain → ¬F.read w Y →
    ∃ v s t, Path w s v ∧ Witness C v F t ∧ ¬C v (t.use (run s Y))
  kind : F = .ident C ∨ (0 < F.gain ∧ ∀ ⦃w r⦄, Path u r w → Stable W (F.read w))

theorem Admits.after (a : Admits W C u F) (p : Path u r w) : Admits W C w F := by
  refine ⟨fun {_ _} q => a.shape (p.combine q),fun {_ _} q => a.forward (p.combine q),
    fun {_ _} q => a.separate (p.combine q),?_⟩
  rcases a.kind with l|⟨n,r⟩
  · exact .inl l
  exact .inr ⟨n,fun {_ _} q => r (p.combine q)⟩

theorem Admits.arity (a : Admits W C w F) (g : F.read w Y) : ar Y = depth w+F.gain :=
  a.shape (.start _) g

theorem Admits.move (a : Admits W C w F) (p : Path w r v) (g : F.read w Y) :
    F.read v (run r Y) := a.forward (.start _) p g

theorem Admits.reject (a : Admits W C w F) (b : ar Y = depth w + F.gain) (d : ¬F.read w Y) :
    ∃ v s t, Path w s v ∧ Witness C v F t ∧ ¬C v (t.use (run s Y)) :=
  a.separate (.start _) b d

def Acts (W : T → Prop) (C : Table L T) (u : World L) (X : T) :=
  ∀ ⦃F⦄, Admits W C u F → ∀ ⦃Y⦄, F.read u Y → F.read u (Y ⋈ X)

structure Meets (W : T → Prop) (C : Table L T) (w : World L) (X : T) : Prop where
  base : depth w = 0 → W X
  plus : ∀ ⦃B u⦄, w = B::u → u ≠ [] → Acts W C u X

structure System (W : T → Prop) (C : Table L T) : Prop where
  eqn : ∀ ⦃w⦄, WorldOK w → ∀ X, C w X ↔ ar X = depth w ∧
    ∀ ⦃v r⦄, Path w r v → Meets W C v (run r X)

def Sealed (W : T → Prop) (C : Table L T) :=
  ∀ ⦃w⦄, WorldOK w → Stable W (C w)

theorem System.shape (d : System W C) (l : WorldOK w) (c : C w X) : ar X = depth w :=
  ((d.eqn l X).mp c).1

theorem System.forward (d : System W C) (l : WorldOK w) (a : Path w r v)
    (c : C w X) : C v (run r X) := by
  obtain ⟨m,p⟩ := (d.eqn l X).mp c
  apply (d.eqn (a.ok l) _).mpr
  refine ⟨by rw [a.fits.ar_run (Nat.le_of_eq m.symm),m,a.dep],?_⟩
  intro z s h
  rw [←run_sum]
  exact p (a.combine h)

theorem System.now (d : System W C) (l : WorldOK w) (c : C w X) : Meets W C w X :=
  ((d.eqn l X).mp c).2 (.start w)

theorem System.apply (d : System W C) (l : WorldOK (B::u)) (ne : u ≠ [])
    (c : C (B::u) X) : Acts W C u X :=
  (d.now l c).plus rfl ne

theorem System.identity (d : System W C) (l : WorldOK w) : Admits W C w (.ident C) := by
  refine ⟨fun {_ _} a {_} h => d.shape (a.ok l) h,
    fun {_ _} a {_ _} b {_} h => d.forward (a.ok l) b h,?_,.inl rfl⟩
  intro v r p Y _ bad
  exact ⟨v,[],.pass,.start _,⟨.pass (Nat.le_refl _),fun {_ _} _ {_} s => s⟩,bad⟩

theorem Admits.stable (a : Admits W C w F) (h : Sealed W C) (l : WorldOK w) :
    Stable W (F.read w) := by
  rcases a.kind with rfl|⟨_,s⟩
  · exact h l
  exact s (.start w)

theorem System.failure (d : System W C) (l : WorldOK (B::u)) (ne : u ≠ [])
    (m : ar X = depth (B::u)) (bad : ¬C (B::u) X) :
    ∃ v r F Y, Path (B::u) r (B::v) ∧ v ≠ [] ∧ Admits W C v F ∧
      F.read v Y ∧ ¬F.read v (Y ⋈ run r X) := by
  apply Classical.byContradiction
  intro a
  apply bad
  apply (d.eqn l X).mpr
  refine ⟨m,?_⟩
  intro w r p
  obtain ⟨v,rfl⟩ := p.first
  have i := p.len
  rw [List.length_cons,List.length_cons] at i
  have j := List.length_pos_iff.mpr ne
  refine ⟨by rw [depth_cons];intro z;omega,?_⟩
  intro A t eq tne F f Y y
  cases eq
  exact Classical.byContradiction fun n => a ⟨_,_,_,_,p,tne,f,y,n⟩

theorem Maps.localize (a : Maps w F H t) (p : Path w r v) :
    Maps v F H (t.carry r) := by
  refine ⟨?_,?_⟩
  · rw [p.dep,Nat.add_right_comm _ r.length,Nat.add_right_comm _ r.length H.gain]
    exact a.ports.carry p.fits
  intro z s q Y h
  rw [Test.carry_sum]
  exact a.persist (p.combine q) h

theorem Maps.compose (a : Maps w F H t) {K : Family L T} (b : Maps w H K g) :
    Maps w F K (t ▷ g) :=
  ⟨a.ports.chain b.ports,fun {_ _} p {_} h => b.persist p (a.persist p h)⟩

theorem Maps.here (a : Maps w F H t) (b : F.read w X) : H.read w (t.use X) := by
  simpa using a.persist (.start w) b

theorem Maps.reject (a : Maps w F H t) (b : Admits W C w H)
    (m : ar X = depth w+F.gain) (n : ¬H.read w (t.use X)) :
    ∃ v r g, Path w r v ∧ Witness C v F g ∧ ¬C v (g.use (run r X)) := by
  obtain ⟨v,r,g,p,h,bad⟩ := b.reject (a.ports.arity m) n
  rw [a.ports.transport p.fits m] at bad
  exact ⟨_,_,_,p,(a.localize p).compose h,bad⟩

end Frame
