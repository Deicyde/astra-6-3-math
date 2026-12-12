import FrameCandidates

/-! Ground tests need not stop when they first reach arity zero. They
may include insertions at zero, which are never extra insertions. -/
namespace Frame
open Places Sites

variable {L T : Type} [Sites L] [Places T]
  {w v u : World L} {r s : Route} {A B : L}
  {W : T → Prop} {C : Table L T} {F : Family L T}

inductive Op : Nat → Nat → Test T → Prop where
  | pass {a} : Op a a .pass
  | extra {a p} (l : p.pos ≤ a) : Op a (a+1) (.extra p)
  | add {a X} (l : a ≤ ar X+1) : Op a (ar X) (.add X)
  | chain {a b c t u} : Op a b t → Op b c u → Op a c (t ▷ u)

variable {X Y : T} {t g : Test T} {a b c : Nat} {p : Slot}

theorem Ports.op (f : Ports a b c t) : Op b c t := by
  induction f with
  | pass => exact .pass
  | add _ _ l => exact .add l
  | extra _ l => exact .extra l
  | chain _ _ i j => exact .chain i j

theorem Op.slots (h : Fits a r) : Op a (a+r.length) (Test.slots r : Test T) := by
  induction r generalizing a with
  | nil => exact .pass
  | cons p r ih =>
    rw [Fits] at h
    rw [List.length_cons,show a+(r.length+1) = a+1+r.length by omega]
    exact .chain (.extra h.1) (ih h.2)

theorem Op.arity (f : Op b c t) (m : ar X = b) : ar (t.use X) = c := by
  induction f generalizing X with
  | pass => exact m
  | add => exact ar_graft _ _
  | extra g => rw [Test.use,ar_ins _ _ (by omega),m]
  | chain _ _ ih jh => exact jh (ih m)

def Tested (W S : T → Prop) (a : Nat) :=
  ∀ ⦃X⦄, ar X = a → ¬S X → ∃ t, Op a 0 t ∧
    (∀ ⦃Y⦄, S Y → W (t.use Y)) ∧ ¬W (t.use X)

theorem Tested.all {P : T → Prop} (h : Tested W P a) (m : ar X = a)
    (c : ∀ t, Op a 0 t → (∀ ⦃Y⦄, P Y → W (t.use Y)) → W (t.use X)) : P X := by
  apply Classical.byContradiction
  intro n
  obtain ⟨t,p,b,r⟩ := h m n
  exact r (c _ p b)

theorem Tested.shift {P Q : T → Prop} (h : Tested W Q b) (o : Op a b t)
    (z : ∀ ⦃Y⦄, P Y → Q (t.use Y)) (m : ar X = a) (n : ¬Q (t.use X)) :
    ∃ g, Op a 0 g ∧ (∀ ⦃Y⦄, P Y → W (g.use Y)) ∧ ¬W (g.use X) := by
  obtain ⟨g,p,b,r⟩ := h (o.arity m) n
  exact ⟨_,o.chain p,fun {_} k => b (z k),r⟩

def TestedAt (W : T → Prop) (C : Table L T) (A : L) :=
  ∀ ⦃v⦄, WorldOK (A::v) → Tested W (C (A::v)) (depth (A::v))

theorem Admits.ground (h : Admits W C (A::u) F) (l : WorldOK (A::u))
    (gt : TestedAt W C A) : Tested W (F.read (A::u)) (depth (A::u)+F.gain) := by
  intro X m n
  obtain ⟨v,r,t,p,a,bad⟩ := h.reject m n
  obtain ⟨v,rfl⟩ := p.first
  have i := p.fits.mono (Nat.le_add_right _ F.gain)
  have op : Op (depth (A::u)+F.gain) (depth (A::v)) (Test.slots r ▷ t) := by
    apply Op.chain (Op.slots i)
    rw [Nat.add_right_comm,←p.dep]
    exact a.ports.op
  apply (gt (p.ok l)).shift op _ m
  · rw [Test.use,Test.slots_use];exact bad
  intro Y y
  rw [Test.use,Test.slots_use]
  exact a.here (h.move p y)

theorem System.groundAt (d : System W C) (B : L) : TestedAt W C B := by
  induction B using (Sites.wf (L:=L)).induction with
  | h B ih =>
    intro u l X m n
    apply Classical.byContradiction
    intro no
    apply n
    apply (d.eqn l X).mpr
    refine ⟨m,?_⟩
    intro v r p
    obtain ⟨v,rfl⟩ := p.first
    have op : Op (depth (B::u)) (depth (B::v)) (Test.slots r : Test T) := by
      rw [p.dep]
      exact Op.slots p.fits
    have ok := p.ok l
    constructor
    · intro j
      apply Classical.byContradiction
      intro b
      rw [j] at op
      apply no
      refine ⟨_,op,?_,?_⟩
      · intro Y y
        rw [Test.slots_use]
        exact (d.now ok (d.forward l p y)).base j
      rw [Test.slots_use];exact b
    intro D w e ne F a Y y
    cases e
    cases v with
    | nil => exact False.elim (ne rfl)
    | cons A w =>
      have h := a.ground (ok.tail ne) (ih A ok.before)
      have g := a.arity y
      have k := (ok.tail ne).len
      have add : Op (depth (B::A::w)) (depth (A::w)+F.gain) (.add Y) := by
        rw [←g,depth_cons];exact .add (by omega)
      apply Classical.byContradiction
      intro b
      apply no
      apply h.shift (op.chain add) _ m
      · rw [Test.use,Test.slots_use];exact b
      intro Z z
      rw [Test.use,Test.slots_use]
      exact d.apply ok ne (d.forward l p z) a y

theorem System.familyGround (d : System W C) (a : Admits W C u F) (l : WorldOK u) :
    Tested W (F.read u) (depth u+F.gain) := by
  cases u with
  | nil => exact False.elim (l.1 rfl)
  | cons A w => exact a.ground l (d.groundAt A)

end Frame
