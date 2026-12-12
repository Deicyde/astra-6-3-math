import FrameBand
import FrameStamp
import FrameImages
import FrameSiblings

/-! Isolate the precise finite-pattern reflection statement in the
higher-color argument. The masks only specify comparisons of level
strictly below s. Neither termination of the child nor successful
application by a tip occurs in the conclusion of reflection. -/
namespace Frame
open Sites Piece Places

variable {L : Type} [Sites L] {h : Nat} {R : Levels L}
  {C : Table L (Piece h)} {u v e f : World L} {A B : L} {P : Spine (Piece h)}
  {J : Masks} {s : Nat}

def Short (h s : Nat) (J : Masks) (e : List L) :=
  ∀ i, i < e.length → ∀ j, 2 ≤ j → j < h+2 → enabled (J i) j → j < s

def Carries (h : Nat) (R : Levels L) (J : Masks) (e : List L) (B : L) :=
  ∀ i M, e[i]? = some M → ∀ j, 2 ≤ j → j < h+2 → enabled (J i) j → R j M B

def Permits (J : Masks) (e : List L) (A : L) :=
  ∀ i M, e[i]? = some M → permit M A (J i)

def Mirrors (R : Levels L) (C : Table L (Piece h)) :=
  ∀ ⦃s A B u e P J⦄, 2 ≤ s → s < h+2 → R s A B →
    Band good C u (A::e) P → WorldOK (B::reach u (A::e)) →
    Short h s J (A::e) → Carries h R J (A::e) B →
    ∃ f, Band good C u f P ∧ Above A (reach u f) ∧ Permits J f A

theorem WorldOK.earlier {w : World L} (o : WorldOK w) (g : Above A w)
    (x : AtPos w i B) : rel B A := by
  induction x generalizing A with
  | here => exact g
  | @prev w B M i x ih =>
    have y := x.lt
    have p : w ≠ [] := List.length_pos_iff.mp (by omega)
    have l := o.tail p
    have z : Above M w := (show Above M w ∧ Orderly w from o.2).1
    exact Sites.trans (ih l z) (show rel M A from g)

theorem Band.before (b : Band good C u (B::e) P) (a : Above A (reach u (B::e))) :
    rel B A := b.ok.earlier a (AtPos.get _ (i:=0) (by simp))

theorem Band.insert (b : Band good C u e P) (a : Above A (reach u e)) (m : Permits J e A) :
    Path (A::u) (cascade u.length P.count J) (A::reach u e) := by
  induction b generalizing J with
  | @last u B Q o _ =>
    have p : permit B A (J 0) := m 0 B (by simp)
    have l : Above B u := (show Above B u ∧ Orderly u from o.2).1
    exact Path.single (.here (show rel B A from a) l p)
  | @head u e B Q P o c b ih =>
    have t := (Band.head o c b).before a
    have p : permit B A (J 0) := m 0 B (by simp)
    have l : Above B u := (show Above B u ∧ Orderly u from o.2).1
    have f := Path.single (Step.here t l p)
    have tail : Permits J.tail e A := by
      intro i M g
      exact m (i+1) M (by rw [List.getElem?_cons_succ];exact g)
    exact f.combine (ih a tail)

theorem Band.replay (b : Band good C u (A::e) P) (d : System good C)
    (m : Mirrors R C) (lo : 2 ≤ s) (hi : s < h+2) (t : R s A B)
    (w : WorldOK (B::reach u (A::e))) (z : Short h s J (A::e)) (k : Carries h R J (A::e) B)
    (q : Nat) :
    ∃ M, WorldOK (M::u) ∧ C (M::u) (Spine.spiral J q u.length P) := by
  induction q generalizing P u with
  | zero => exact ⟨A,b.first,b.close d⟩
  | succ q ih =>
    obtain ⟨f,c,a,g⟩ := m lo hi t b w z k
    have p := c.insert a g
    have h := b.move p
    have l := (p.reach e).lift B
    obtain ⟨M,ok,x⟩ := ih h (l.ok w)
    cases f with
    | nil =>
      have z := c.length
      rw [List.length_nil] at z
      have := P.pos;omega
    | cons E f =>
      rw [Spine.spiral]
      rw [reach_length,c.length] at x
      exact ⟨E,c.first,c.fill d ok x⟩

end Frame
