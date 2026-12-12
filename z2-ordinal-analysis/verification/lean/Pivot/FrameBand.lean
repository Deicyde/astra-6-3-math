import FramePosition
import FrameExpose
import FrameSpine

namespace Frame
open Sites Places

/-! Labels of a block of certified frames. The prefix is a world
in reverse order, while the labels added by the block are in the
same order as their corresponding frames. -/

variable {L T : Type} [Sites L] [Places T]

inductive Band (W : T → Prop) (C : Table L T) : World L → List L → Spine T → Prop where
  | last {u : World L} {A : L} {Q : Chunk T} (l : WorldOK (A::u))
      (c : Certified W C (A::u) Q) : Band W C u [A] (.last Q)
  | head {u e : World L} {A : L} {Q : Chunk T} {P : Spine T} (l : WorldOK (A::u))
      (c : Certified W C (A::u) Q) (b : Band W C (A::u) e P) :
      Band W C u (A::e) (.head Q P)

variable {W : T → Prop} {C D : Table L T} {F : Family L T}
  {P : Spine T} {Q : Chunk T} {u v w e : World L} {A B : L} {X Y : T} {r : Route}

namespace Band

theorem length (b : Band W C u e P) : e.length = P.count := by
  induction b with
  | last => rfl
  | head _ _ _ ih => rw [List.length_cons,Spine.count,ih]

theorem bank (b : Band W C u e P) : Bank u.length P := by
  induction b with
  | last _ c => exact .last c.rises
  | head _ c _ ih => exact .head c.rises ih

theorem first (b : Band W C u (A::e) P) : WorldOK (A::u) := by cases b <;> assumption

theorem ok (b : Band W C u e P) : WorldOK (reach u e) := by
  induction b with
  | last l => exact l
  | head _ _ _ ih => exact ih

theorem move (b : Band W C u (A::e) P) (p : Path (A::u) r (A::v)) :
    Band W C v (A::e) (P.move r) := by
  generalize eq : A::e = g at b ⊢
  induction b generalizing A e v with
  | last l c => cases eq;exact .last (p.ok l) (c.move p)
  | @head u e B Q P l c f ih =>
    cases eq
    cases e with
    | nil => have z := f.length;rw [List.length_nil] at z;have := P.pos;omega
    | cons E e => exact .head (p.ok l) (c.move p) (ih (p.lift E) rfl)

theorem close (b : Band W C u (A::e) P) (d : System W C) : C (A::u) P.close := by
  generalize eq : A::e = g at b
  induction b generalizing A e with
  | last _ c => cases eq;exact c.close
  | @head u e B Q P _ c f ih =>
    cases eq
    cases e with
    | nil => have z := f.length;rw [List.length_nil] at z;have := P.pos;omega
    | cons E e => exact c.above d f.first (by simp) (ih rfl)

theorem fill (b : Band W C u (A::e) P) (d : System W C)
    (l : WorldOK (B::reach u (A::e))) (x : C (B::reach u (A::e)) X) :
    C (A::u) (P.fill X) := by
  generalize eq : A::e = g at b l x
  induction b generalizing A e with
  | last _ c => cases eq;exact c.above d l (by simp) x
  | @head u e M Q P _ c f ih =>
    cases eq
    cases e with
    | nil => have z := f.length;rw [List.length_nil] at z;have := P.pos;omega
    | cons E e => exact c.above d f.first (by simp) (ih rfl l x)

end Band

theorem Suffix.unfold (g : Suffix W C D (A::u) X) :
    D (A::u) X ∨ ∃ e P B Z, Band W C u (A::e) P ∧
      WorldOK (B::reach u (A::e)) ∧ D (B::reach u (A::e)) Z ∧ X = P.fill Z := by
  generalize eq : A::u = w at g
  induction g generalizing A u with
  | tip _ d => cases eq;exact .inl d
  | @next w Y M Q n c g ih =>
    cases eq
    have l := g.ok.tail n
    rcases ih (A:=M) (u:=A::u) rfl with t|⟨e,P,B,Z,b,ok,t,rfl⟩
    · exact .inr ⟨[],.last Q,M,_,.last l c,g.ok,t,rfl⟩
    exact .inr ⟨M::e,.head Q P,B,Z,.head l c b,ok,t,rfl⟩

end Frame
