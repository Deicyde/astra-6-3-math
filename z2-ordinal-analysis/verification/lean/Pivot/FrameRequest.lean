import FrameMirror
import FrameCausal

/-! A comparison of level s asks for preservation of finite
patterns whose additional obligations only mention levels below s.
The observations at labels are parameters in this file. -/
namespace Frame
open Sites

abbrev Observations (L : Type) (h : Nat) :=
  L → World L → Chunk (Piece h) → Prop

variable {L : Type} [Sites L] {h : Nat}

inductive Recorded (O : Observations L h) : World L → List L → Spine (Piece h) → Prop where
  | last {u : World L} {A : L} {Q : Chunk (Piece h)} (l : WorldOK (A::u))
      (c : O A u Q) : Recorded O u [A] (.last Q)
  | head {u e : World L} {A : L} {Q : Chunk (Piece h)} {P : Spine (Piece h)}
      (l : WorldOK (A::u)) (c : O A u Q) (b : Recorded O (A::u) e P) :
      Recorded O u (A::e) (.head Q P)

def Uses (h s : Nat) (R : Levels L) (J : Masks) (e : List L) (B : L) :=
  ∀ i M, e[i]? = some M → ∀ j, 2 ≤ j → j < h+2 → j < s → enabled (J i) j → R j M B

def Request (O : Observations L h) (R : Levels L) (s : Nat) (B : L)
    (u : World L) (P : Spine (Piece h)) (J : Masks) :=
  ∃ e, Recorded O u e P ∧ Above B (reach u e) ∧ Uses h s R J e B

def Covers (O : Observations L h) (R : Levels L) (s : Nat) (A B : L) :=
  rel A B ∧ ∀ u P J, Above A u → Request O R s B u P J → Request O R s A u P J

variable {O V : Observations L h} {R S : Levels L}
  {u e : World L} {A B M D : L} {P : Spine (Piece h)} {J : Masks} {s j : Nat}

theorem Above.trans (a : Above A u) (b : rel A B) : Above B u := by
  cases u with
  | nil => trivial
  | cons M w => exact Sites.trans (show rel M A from a) b

theorem Recorded.length (x : Recorded O u e P) : e.length = P.count := by
  induction x with
  | last => rfl
  | head _ _ _ ih => rw [List.length_cons,Spine.count,ih]

theorem Recorded.ok (x : Recorded O u e P) : WorldOK (reach u e) := by
  induction x with
  | last o => exact o
  | head _ _ _ ih => exact ih

theorem Recorded.precedes (x : Recorded O u e P) (g : Above B (reach u e)) {i : Nat}
    (a : e[i]? = some M) : rel M B := x.ok.earlier g (AtPos.get _ a)

theorem Recorded.change (x : Recorded O u e P) (g : Above B (reach u e))
    (r : ∀ M, rel M B → O M = V M) : Recorded V u e P := by
  induction x with
  | @last u A Q o c =>
    exact .last o (by rw [←r A g];exact c)
  | @head u e A Q P o c b ih =>
    have y := (Recorded.head o c b).precedes g (i:=0) (M:=A) (by simp)
    exact .head o (by rw [←r A y];exact c) (ih g)

theorem Request.change (x : Request O R s B u P J) (r : ∀ M, rel M B → O M = V M)
    (k : ∀ j, j < s → ∀ M, rel M B → (R j M B ↔ S j M B)) :
    Request V S s B u P J := by
  obtain ⟨e,b,a,z⟩ := x
  refine ⟨e,b.change a r,a,?_⟩
  intro i M e j l m u g
  exact (k j u M (b.precedes a e)).mp (z i M e j l m u g)

theorem Covers.change (x : Covers O R s A B)
    (k : ∀ j, j < s → ∀ M D, R j M D ↔ S j M D) : Covers O S s A B := by
  refine ⟨x.1,?_⟩
  intro u P J a t
  have y := t.change (V:=O) (fun _ _ => rfl) (S:=R) (fun j l M _ => (k j l M B).symm)
  exact (x.2 u P J a y).change (fun _ _ => rfl) (fun j l M _ => k j l M A)

def rows (O : Observations L h) (s : Nat) : L → L → Prop :=
  Covers O (fun j => if _b : j < s then rows O j else fun _ _ => False) s
termination_by s

theorem rows_iff : rows O s A B ↔ Covers O (rows O) s A B := by
  let f : Levels L := fun j => if _k : j < s then rows O j else fun _ _ => False
  have eq : rows O s A B = Covers O f s A B := by rw [rows]
  rw [eq]
  exact ⟨fun a => a.change (by intro j l M D;simp [f,l]),fun a => a.change (by intro j l M D;simp [f,l])⟩

theorem rows_before (k : rows O s A B) : rel A B := (rows_iff.mp k).1

theorem rows_trans (a : rows O s A B) (b : rows O s B D) : rows O s A D := by
  obtain ⟨m,x⟩ := rows_iff.mp a
  obtain ⟨n,y⟩ := rows_iff.mp b
  apply rows_iff.mpr
  refine ⟨Sites.trans m n,?_⟩
  intro u P J z t
  exact x _ _ _ z (y _ _ _ (z.trans m) t)

theorem rows_down (a : rows O s A D) (p : rel A B) (q : rel B D)
    (small : ∀ j, 2 ≤ j → j < h+2 → j < s → rows O j B D) : rows O s A B := by
  apply rows_iff.mpr
  refine ⟨p,?_⟩
  rintro u P J z ⟨e,b,g,k⟩
  apply (rows_iff.mp a).2 _ _ _ z
  refine ⟨e,b,g.trans q,?_⟩
  intro i M v j l m r w
  exact rows_trans (k i M v j l m r w) (small j l m r)

end Frame
