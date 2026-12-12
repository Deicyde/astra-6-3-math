import FrameCascade
import FramePosition
import FrameExpose

/-! Only a singleton at the current end is required to respect the
higher comparisons. Earlier frames can contain arbitrary terms. -/
namespace Frame
open Sites Places Piece

abbrev Levels (L : Type) := Nat → L → L → Prop

structure Coherent (h : Nat) (R : Levels L) [Sites L] : Prop where
  trans : ∀ ⦃j A M B⦄, R j A M → R j M B → R j A B
  allow : ∀ ⦃A B n j⦄, permit A B n → 2 ≤ j → j < h+2 → enabled n j → R j A B

def Vertex (R : Levels L) : Table L (Piece h)
  | [], _ => False
  | B::u, X => X.body.size = 1 ∧ X.n = u.length ∧
    ∀ ⦃i A j⦄, AtPos (B::u) i A → 2 ≤ j → X.pin j i 0 → R j A B

variable {L : Type} [Sites L] {R : Levels L} {h : Nat} {X : Piece h} {A B : L}
  {w u v : World L} {p : Slot}

theorem Coherent.step (c : Coherent h R) (t : Step (B::u) p v)
    (x : Vertex R (B::u) X) : Vertex R v (plant p X) := by
  obtain ⟨v,rfl⟩ := t.first
  rw [Vertex] at x ⊢
  obtain ⟨b,n,g⟩ := x
  have k := t.endBound
  have m : p.pos ≤ X.n := by omega
  have l := t.len
  rw [List.length_cons,List.length_cons] at l
  refine ⟨by rw [plant_body,b],by rw [plant_n m];omega,?_⟩
  intro i A j z r e
  rcases Nat.lt_trichotomy i p.pos with q|rfl|q
  · exact g (t.before q z) r ((plant_before m q).mp e)
  · obtain ⟨M,o,d⟩ := t.inserted z
    have jl := ((plant p X).dom e).2.1
    obtain ⟨allow,source⟩ := (plant_at m (by omega) jl X.pos).mp e
    have relation := c.allow d r jl allow
    by_cases q : p.pos = X.n
    · have eq : M = B := AtPos.one o (by rw [q,n];exact .here)
      rw [←eq];exact relation
    rw [Piece.source,if_neg q] at source
    exact c.trans relation (g o r source)
  cases i with
  | zero => omega
  | succ i =>
    exact g (t.after (by omega) z) r ((plant_after m (by omega)).mp e)

theorem Coherent.tips (c : Coherent h R) : Tips (Vertex R : Table L (Piece h)) := by
  constructor
  · intro w o X x
    cases w with
    | nil => exact False.elim (o.1 rfl)
    | cons => exact x.2.1
  intro w r v o p X x
  induction p with
  | start => exact x
  | @next v z r i p t ih =>
    rw [run_sum]
    have g := p.ok o
    cases v with
    | nil => exact False.elim (g.1 rfl)
    | cons => exact c.step t ih

end Frame
