import FrameWorlds

/-! Numerical positions in reverse chains. The first element of the
underlying list has the greatest position. A list of new labels is
always supplied in chronological order. -/
namespace Frame
open Sites

variable {L : Type}

inductive AtPos : World L → Nat → L → Prop where
  | here {w : World L} {A : L} : AtPos (A::w) w.length A
  | prev {w : World L} {A B : L} {i : Nat} (p : AtPos w i A) : AtPos (B::w) i A

def reach (w : World L) : List L → World L
  | [] => w
  | x::e => reach (x::w) e

variable {u v w e : World L} {i k : Nat} {A B : L} {p : Slot} {r : Route}

theorem AtPos.lt (a : AtPos w i A) : i < w.length := by
  induction a with
  | here => simp
  | prev _ ih => rw [List.length_cons];omega

theorem AtPos.endpos (a : AtPos (B::w) w.length A) : A = B := by
  generalize z : w.length = i at a
  cases a with
  | here => rfl
  | prev t => have := t.lt;omega

theorem AtPos.one (a : AtPos w i A) (b : AtPos w i B) : A = B := by
  induction a with
  | here => exact b.endpos.symm
  | prev a ih =>
    cases b with
    | prev b => exact ih b
    | here => have := a.lt;omega

theorem AtPos.remove (a : AtPos (B::w) i A) (k : i < w.length) : AtPos w i A := by
  cases a with
  | here => omega
  | prev t => exact t

@[simp] theorem reach_length (w e : World L) : (reach w e).length = w.length+e.length := by
  induction e generalizing w with
  | nil => rfl
  | cons x e ih => rw [reach,ih,List.length_cons,List.length_cons];omega

theorem AtPos.extend (a : AtPos w i A) (e : List L) : AtPos (reach w e) i A := by
  induction e generalizing w with
  | nil => exact a
  | cons _ e ih => exact ih (.prev a)

theorem AtPos.get (w : World L) (m : e[i]? = some A) : AtPos (reach w e) (w.length+i) A := by
  induction e generalizing w i with
  | nil => simp at m
  | cons B e ih =>
    rw [reach]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at m
      subst B
      exact (AtPos.here (w:=w)).extend e
    | succ i =>
      rw [List.getElem?_cons_succ] at m
      rw [show w.length+(i+1)=(B::w).length+i by rw [List.length_cons];omega]
      exact ih _ m

variable [Sites L]

theorem Path.reach (t : Path u r v) (e : List L) : Path (Frame.reach u e) r (Frame.reach v e) := by
  induction e generalizing u v with
  | nil => exact t
  | cons A _ ih => exact ih (t.lift A)

theorem Step.before (t : Step u p v) (l : i < p.pos) (x : AtPos v i A) : AtPos u i A := by
  induction t with
  | @here X Y w _ _ _ _ =>
    change i < w.length at l
    exact .prev ((x.remove (by rw [List.length_cons];omega)).remove l)
  | @lift X u v p t ih =>
    have b := t.bound
    have z := t.len
    unfold depth at b
    exact .prev (ih l (x.remove (by omega)))

theorem Step.after (t : Step u p v) (l : p.pos ≤ i) (x : AtPos v (i+1) A) : AtPos u i A := by
  induction t with
  | @here X Y w _ _ _ _ =>
    change w.length ≤ i at l
    have z := x.lt
    rw [List.length_cons,List.length_cons] at z
    have n : i = w.length := by omega
    subst i
    have e : AtPos (X::Y::w) (Y::w).length X := .here
    have eq := x.one e
    subst A;exact .here
  | @lift X u v p t ih =>
    have z := t.len
    have h := x.lt
    rw [List.length_cons] at h
    by_cases b : i+1 < v.length
    · exact .prev (ih l (x.remove b))
    have g : i+1 = v.length := by omega
    rw [g] at x
    have e := x.endpos
    subst A
    rw [show i=u.length by omega]
    exact .here

theorem Step.inserted (t : Step u p v) (x : AtPos v p.pos A) :
    ∃ B, AtPos u p.pos B ∧ permit A B p.mask := by
  induction t with
  | @here X Y w _ _ _ m =>
    have a : AtPos (X::Y::w) w.length Y := .prev .here
    have eq := x.one a
    subst A;exact ⟨_,.here,m⟩
  | @lift X u v p t ih =>
    have b := t.bound
    have z := t.len
    unfold depth at b
    obtain ⟨B,y,m⟩ := ih (x.remove (by omega))
    exact ⟨_,.prev y,m⟩

theorem Step.endBound (t : Step (B::u) p (B::v)) : p.pos ≤ u.length := by
  have m := t.bound
  rw [depth_cons] at m;exact m

end Frame
