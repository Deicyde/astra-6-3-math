import FrameCandidates

/-! The equations have a solution by ordinary well-founded recursion
in the metatheory, unique on orderly chains. This checks the locality
of the definition. Coding such tables inside a subsystem of analysis
has separate comprehension and choice requirements. -/
namespace Frame
open Places Sites

variable {L T : Type} [Sites L] [Places T]
  {W : T → Prop} {C D : Table L T} {F : Family L T}
  {A B : L} {w v u : World L} {X : T}

def Agree (C D : Table L T) (w : World L) :=
  ∀ ⦃v r⦄, Path w r v → C v = D v

omit [Places T] in
theorem Agree.symm (l : Agree C D w) : Agree D C w :=
  fun {_ _} p => (l p).symm

theorem Admits.positive (a : Admits W C w F) (l : Agree C D w)
    (m : 0 < F.gain) : Admits W D w F := by
  have pos : 0 < F.gain ∧ ∀ ⦃v r⦄, Path w r v → Stable W (F.read v) := by
    rcases a.kind with h|h
    · subst F;exact False.elim (Nat.lt_irrefl _ m)
    exact h
  refine ⟨a.shape,a.forward,?_,.inr pos⟩
  intro v r p Y y no
  obtain ⟨z,s,t,q,h,bad⟩ := a.separate p y no
  have b := p.combine q
  rw [l b] at bad
  refine ⟨_,_,_,q,⟨h.ports,?_⟩,bad⟩
  intro u i g Z ok
  change D u _
  rw [←l (b.combine g)]
  exact h.persist g ok

theorem Admits.zero (a : Admits W C w (Family.ident C)) (l : Agree C D w) :
    Admits W D w (Family.ident D) := by
  refine ⟨?_,?_,?_,.inl rfl⟩
  · intro v r p Y y
    change D v Y at y
    rw [←l p] at y
    exact a.shape p y
  · intro v r p z s q Y y
    change D v Y at y
    change D z _
    rw [←l p] at y
    rw [←l (p.combine q)]
    exact a.forward p q y
  intro v r _ Y _ no
  exact ⟨_,_,_,.start _,⟨.pass (Nat.le_refl _),fun {_ _} _ {_} h => h⟩,no⟩

theorem Acts.change (x : Acts W C w X) (l : Agree C D w) : Acts W D w X := by
  intro F f Y y
  rcases f.kind with rfl|⟨m,_⟩
  · change D w Y at y
    change D w _
    rw [←l (.start _)] at y ⊢
    exact x (f.zero l.symm) y
  exact x (f.positive l.symm m) y

def LowerEq (C D : Table L T) (B : L) :=
  ∀ ⦃A v⦄, rel A B → WorldOK (A::v) → C (A::v) = D (A::v)

omit [Places T] in
theorem LowerEq.symm (l : LowerEq C D B) : LowerEq D C B :=
  fun {_ _} r w => (l r w).symm

theorem Meets.change (x : Meets W C (B::w) X) (o : WorldOK (B::w))
    (l : LowerEq C D B) : Meets W D (B::w) X := by
  refine ⟨x.base,?_⟩
  intro A u e n
  cases e
  apply (x.plus rfl n).change
  cases w with
  | nil => exact False.elim (n rfl)
  | cons A u =>
    intro v r p
    obtain ⟨v,rfl⟩ := p.first
    exact l o.before (p.ok (o.tail n))

def solve (W : T → Prop) (C : Table L T) (w : World L) (X : T) :=
  ar X = depth w ∧ ∀ ⦃v r⦄, Path w r v → Meets W C v (run r X)

theorem solve.sub (l : LowerEq C D B) (o : WorldOK (B::u))
    (g : solve W C (B::u) X) : solve W D (B::u) X := by
  refine ⟨g.1,?_⟩
  intro v r p
  obtain ⟨v,rfl⟩ := p.first
  exact (g.2 p).change (p.ok o) l

theorem solve.unique (l : LowerEq C D B) (o : WorldOK (B::u)) :
    solve W C (B::u) X ↔ solve W D (B::u) X := ⟨sub l o,sub l.symm o⟩

theorem System.unique (c : System W C) (d : System W D) (o : WorldOK w) : C w = D w := by
  cases w with
  | nil => exact False.elim (o.1 rfl)
  | cons B w =>
    induction B using (Sites.wf (L:=L)).induction generalizing w with
    | h B ih =>
      funext X
      apply propext
      rw [c.eqn o,d.eqn o]
      exact solve.unique (fun {_ _} l ok => ih _ l _ ok) o

open Classical in
noncomputable def prior (B : L) (f : ∀ A, rel A B → Table L T) : Table L T
  | [], _ => False
  | A::w, X => if l : rel A B then f A l (A::w) X else False

noncomputable def row (W : T → Prop) (B : L) : Table L T :=
  (Sites.wf (L:=L)).fix (C:=fun _ => Table L T)
    (fun B f => solve W (prior B f)) B

noncomputable def values (W : T → Prop) : Table L T
  | [], _ => False
  | A::w, X => row W A (A::w) X

theorem values_system (W : T → Prop) : System W (values W : Table L T) := by
  constructor
  intro w o X
  cases w with
  | nil => exact False.elim (o.1 rfl)
  | cons B u =>
    change row W B (B::u) X ↔ solve W (values W) (B::u) X
    conv => lhs;unfold row;rw [WellFounded.fix_eq]
    apply solve.unique _ o
    intro A v l _
    funext Z
    rw [prior,dif_pos l]
    rfl

end Frame
