import FrameRibbon
import FrameRestriction

/-! Certificates for finite lists. They imply both closed membership
and the two ways of attaching another term at the open end. -/
namespace Frame
open Places

variable {L T : Type} [Sites L] [Places T]

def Test.build : Test T → Chunk T → Chunk T
  | pass, Q => Q
  | add Y, Q => .more Y Q
  | extra p, Q => Q.adj p
  | chain g h, Q => h.build (g.build Q)

variable {a b c : Nat} {X Y Z : T} {Q : Chunk T} {r s : Route} {t : Test T}
  {W : T → Prop} {C : Table L T} {F : Family L T} {u v w : World L} {B : L}

theorem Ports.build (p : Ports a b c t) (h : Rises a b Q) : Rises a c (t.build Q) := by
  induction p generalizing Q with
  | pass => exact h
  | extra l m => exact h.adj l m
  | add l m n => exact .more m l n h
  | chain _ _ i j => exact j (i h)

theorem Ports.close (p : Ports a b c t) (h : Rises a b Q) :
    (t.build Q).close = t.use Q.close := by
  induction p generalizing Q with
  | pass | add => rfl
  | extra _ m => exact h.adj_close m
  | chain l _ i j => rw [Test.build,j (l.build h),i h];rfl

theorem Ports.fill (p : Ports a b c t) (h : Rises a b Q) (m : ar Z ≤ a+1) :
    (t.build Q).fill Z = t.use (Q.fill Z) := by
  induction p generalizing Q with
  | pass | add => rfl
  | extra _ e => exact h.adj_fill (by omega) e
  | chain l _ i j => rw [Test.build,j (l.build h),i h];rfl

theorem Ports.build_move (p : Ports a b c t) (h : Rises a b Q) (f : Fits a r) :
    (t.build Q).move r = (t.carry r).build (Q.move r) := by
  induction p generalizing Q with
  | pass | add => rfl
  | extra l k => exact h.adj_move f l k
  | chain l _ i j => rw [Test.build,j (l.build h),i h];rfl

def Certified (W : T → Prop) (C : Table L T) (w : World L) (Q : Chunk T) :=
  ∃ F Y t, Admits W C w F ∧ F.read w Y ∧ Witness C w F t ∧ t.build (.one Y) = Q

theorem Admits.one (a : Admits W C w F) (y : F.read w Y) :
    Rises (depth w) (depth w+F.gain) (.one Y) := by
  rw [←a.arity y]
  exact .one (by rw [a.arity y];omega)

theorem System.single (d : System W C) (l : WorldOK w) (x : C w X) :
    Certified W C w (.one X) :=
  ⟨_,X,.pass,d.identity l,x,⟨.pass (Nat.le_refl _),fun {_ _} _ {_} h => h⟩,rfl⟩

namespace Certified

theorem rises (c : Certified W C w Q) : Rises (depth w) (depth w) Q := by
  obtain ⟨F,Y,t,h,y,g,rfl⟩ := c
  exact g.ports.build (h.one y)

theorem close (c : Certified W C w Q) : C w Q.close := by
  obtain ⟨F,Y,t,h,y,g,rfl⟩ := c
  rw [g.ports.close (h.one y)]
  exact g.here y

theorem move (c : Certified W C w Q) (p : Path w r v) : Certified W C v (Q.move r) := by
  obtain ⟨F,Y,t,h,y,g,rfl⟩ := c
  rw [g.ports.build_move (h.one y) p.fits]
  exact ⟨_,_,_,h.after p,h.move p y,g.localize p,rfl⟩

theorem fill (c : Certified W C w Q) (l : ar Z ≤ depth w+1) (a : Acts W C w Z) :
    C w (Q.fill Z) := by
  obtain ⟨F,Y,t,h,y,g,rfl⟩ := c
  rw [g.ports.fill (h.one y) l]
  exact g.here (a h y)

theorem same (c : Certified W C w Q) (d : System W C) (s : Sealed W C)
    (l : WorldOK w) (x : C w X) : C w (Q.fill X) :=
  c.fill (by rw [d.shape l x];omega) (d.same s l x)

theorem above (c : Certified W C w Q) (d : System W C) (l : WorldOK (B::w))
    (n : w ≠ []) (x : C (B::w) X) : C w (Q.fill X) :=
  c.fill (by rw [d.shape l x,depth_cons,(l.tail n).len];omega) (d.apply l n x)

end Certified

/-- A failed action can always be tested by attaching the argument
to one certified list after taking a path. -/
theorem Admits.expose (a : Admits W C w F) (h : F.read w Y)
    (m : ar X = depth w+1) (no : ¬F.read w (Y ⋈ X)) :
    ∃ v r Q, Path w r v ∧ Certified W C v Q ∧ ¬C v (Q.fill (run r X)) := by
  have n := a.arity h
  obtain ⟨v,r,t,p,g,bad⟩ := a.reject (by rw [ar_graft,n]) no
  rw [p.fits.graft (by omega) (by omega) (by omega)] at bad
  have ok := (a.after p).one (a.move p h)
  refine ⟨v,r,_,p,⟨_,_,_,a.after p,a.move p h,g,rfl⟩,?_⟩
  rw [g.ports.fill ok (Nat.le_of_eq (p.arity m))]
  exact bad

end Frame
