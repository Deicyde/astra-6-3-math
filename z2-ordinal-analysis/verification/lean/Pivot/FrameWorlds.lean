import FrameTests

/-! The endpoint is the first list entry. A world therefore lists
its labels in reverse order. Extending a world retains the endpoint. -/
namespace Frame

class Sites (L : Type) where
  rel : L → L → Prop
  wf : WellFounded rel
  trans : ∀ {x y z}, rel x y → rel y z → rel x z
  permit : L → L → Nat → Prop

open Sites
abbrev World (L : Type) := List L

def depth {L : Type} (w : World L) := w.length-1

variable {L : Type} [Sites L]

def Above (x : L) : World L → Prop
  | [] => True
  | y::_ => rel y x

def Orderly : World L → Prop
  | [] => True
  | x::w => Above x w ∧ Orderly w

def WorldOK (w : World L) := w ≠ [] ∧ Orderly w

inductive Step : World L → Slot → World L → Prop where
  | here {x y : L} {w : World L} {j : Nat} (m : rel y x)
      (l : Above y w) (p : permit y x j) :
      Step (x::w) ⟨w.length,j⟩ (x::y::w)
  | lift {x : L} {v w : World L} {p : Slot} (u : Step v p w) :
      Step (x::v) p (x::w)

inductive Path : World L → Route → World L → Prop where
  | start (w : World L) : Path w [] w
  | next {u v w : World L} {r : Route} {p : Slot}
      (a : Path u r v) (b : Step v p w) : Path u (r++[p]) w

variable {u v w y z e g : World L} {p : Slot} {r s : Route} {A B : L}

omit [Sites L] in
@[simp] theorem depth_cons (x : L) (w : World L) : depth (x::w) = w.length :=
  Nat.add_sub_cancel _ _

theorem WorldOK.len (l : WorldOK w) : w.length = depth w + 1 := by
  have a := List.length_pos_iff.mpr l.1
  unfold depth;omega

theorem WorldOK.tail (l : WorldOK (A::w)) (q : w ≠ []) : WorldOK w :=
  ⟨q,(show Above A w ∧ Orderly w from l.2).2⟩

theorem WorldOK.before (l : WorldOK (A::B::w)) : rel B A :=
  (show Above A (B::w) ∧ Orderly (B::w) from l.2).1

theorem WorldOK.cut (l : WorldOK (e++w)) (q : w ≠ []) : WorldOK w := by
  induction e with
  | nil => exact l
  | cons a e ih => exact ih (l.tail (by simp [q]))

theorem Step.ne (h : Step u p v) : u ≠ [] ∧ v ≠ [] := by cases h <;> simp

theorem Step.len (h : Step u p v) : v.length = u.length+1 := by
  induction h <;> simp_all

theorem Step.dep (h : Step u p v) : depth v = depth u+1 := by
  have b := List.length_pos_iff.mpr h.ne.1
  unfold depth
  rw [h.len]
  omega

theorem Step.bound (h : Step u p v) : p.pos ≤ depth u := by
  induction h with
  | here => rw [depth_cons];exact Nat.le_refl _
  | lift _ ih => rw [depth_cons];exact Nat.le_trans ih (Nat.sub_le _ _)

theorem Step.first (h : Step (A::u) p v) : ∃ w, v = A::w := by cases h <;> exact ⟨_,rfl⟩

theorem Step.above (h : Step u p v) (x : L) : Above x v = Above x u := by
  cases h <;> rfl

theorem Step.ordered (h : Step u p v) (l : Orderly u) : Orderly v := by
  induction h with
  | here m b _ => exact ⟨m,b,(show _ ∧ _ from l).2⟩
  | lift h ih =>
    rw [Orderly] at l ⊢
    rw [h.above]
    exact ⟨l.1,ih l.2⟩

theorem Step.ok (h : Step u p v) (l : WorldOK u) : WorldOK v :=
  ⟨h.ne.2,h.ordered l.2⟩

theorem Step.stack (h : Step u p v) (e : World L) : Step (e++u) p (e++v) := by
  induction e with
  | nil => exact h
  | cons a e ih => exact .lift ih

theorem Path.single (h : Step u p v) : Path u [p] v := .next (.start _) h

theorem Path.combine (h : Path u r v) (g : Path v s w) : Path u (r++s) w := by
  induction g with
  | start => simpa using h
  | next _ m ih => rw [←List.append_assoc];exact .next ih m

theorem Path.dep (h : Path u r v) : depth v = depth u + r.length := by
  induction h with
  | start => rfl
  | next _ b ih => rw [b.dep,ih,List.length_append,List.length_singleton,Nat.add_assoc]

theorem Path.len (h : Path u r v) : v.length = u.length + r.length := by
  induction h with
  | start => rfl
  | next _ b ih => rw [b.len,ih,List.length_append,List.length_singleton,Nat.add_assoc]

theorem Path.first (h : Path (A::u) r v) : ∃ w, v = A::w := by
  induction h with
  | start => exact ⟨_,rfl⟩
  | next _ b ih => obtain ⟨w,rfl⟩ := ih;exact b.first

theorem Path.ok (h : Path u r v) (l : WorldOK u) : WorldOK v := by
  induction h with
  | start => exact l
  | next _ b ih => exact b.ok ih

theorem Path.stack (h : Path u r v) (e : World L) : Path (e++u) r (e++v) := by
  induction h with
  | start => exact .start _
  | next _ b ih => exact .next ih (b.stack _)

theorem Path.lift (h : Path u r v) (x : L) : Path (x::u) r (x::v) := h.stack [x]

theorem Fits.snoc {a : Nat} (q : Fits a r) (b : p.pos ≤ a+r.length) : Fits a (r++[p]) := by
  induction r generalizing a with
  | nil => exact ⟨b,trivial⟩
  | cons i r ih =>
    rw [Fits] at q
    rw [List.length_cons] at b
    exact ⟨q.1,ih q.2 (by omega)⟩

theorem Path.fits (h : Path u r v) : Fits (depth u) r := by
  induction h with
  | start => trivial
  | next a b ih => exact ih.snoc (by rw [←a.dep];exact b.bound)

end Frame
