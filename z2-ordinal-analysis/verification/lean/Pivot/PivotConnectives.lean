import PivotAdmissible

/-! Compilation of identity, cut and both rules for the negative quantifier. -/
namespace FiniteCopy
open Formula

theorem Covers.add {Γ : Ctx} (u v : Slot Unit) : Covers (u::v::Γ) (u::Γ) := by
  intro s h
  exact Or.inl ((List.mem_cons.mp h).elim (fun e => e ▸ List.mem_cons_self)
    (fun mem => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)))

theorem Covers.add2 {Γ : Ctx} (u v w : Slot Unit) : Covers (u::v::w::Γ) (u::Γ) := by
  intro s h
  rcases List.mem_cons.mp h with rfl|mem
  · exact .inl List.mem_cons_self
  exact .inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)))

theorem Covers.add3 {Γ : Ctx} (u v w : Slot Unit) : Covers (u::v::w::Γ) (u::v::Γ) := by
  intro s h
  rcases List.mem_cons.mp h with rfl|mem
  · exact .inl List.mem_cons_self
  rcases List.mem_cons.mp mem with rfl|m
  · exact .inl (List.mem_cons_of_mem _ List.mem_cons_self)
  exact .inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))

namespace Code

def identity (Γ : Ctx) (A : Source) :=
  (Code.call .dummy).arrange Γ [.plain A.kont, .plain A, .plain .truth]

def save (Γ : Ctx) (A : Source) (b c : Code) :=
  make Γ A.up .truth
    ((b.sub (Sub.wk Unit)).arrange (sources A.up .truth Γ) (raiseCtx (.plain A :: Γ))) c

def cut (Γ : Ctx) (A : Source) (a b : Code) := save Γ A b a

def right (Γ : Ctx) (A B : Source) (b : Code) :=
  let D := neg A B
  let Δ := Slot.plain D.kont :: Γ
  make Δ A B (b.arrange (sources A B Δ) (sources A B Γ)) (identity (.plain D :: Δ) D)

def left (Γ : Ctx) (A B : Source) (p : PairArg Unit) (a b : Code) :=
  let U := A.inst p
  let V := B.inst p
  let D := Slot.plain (neg A B)
  let Δ := D :: Γ
  let Θ := Slot.plain U :: Δ
  let last := (Code.call p).arrange (.plain V :: Θ) [D,.plain U,.plain V]
  let second := save Θ V last (b.arrange (.plain V.kont :: Θ) (.plain V.kont :: Γ))
  save Δ U second (a.arrange (.plain U.kont :: Δ) (.plain U.kont :: Γ))

variable {R : Arithmetic} {Γ : Ctx} {A B : Source} {a b c : Code} {p : PairArg Unit}

theorem identity_ok (l : Slot.plain A ∈ Γ) (r : Slot.plain A.kont ∈ Γ) :
    Proves R Γ (identity Γ A) := by
  apply Proves.arrange
  · have h := Proves.call (R := R) (Γ := []) (A := A.up) (B := .truth) .dummy
    rw [up_inst] at h
    exact h
  simp only [Covers, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    l, r, true_or, or_true, and_self]

theorem save_ok (h : Proves R (.plain A :: Γ) b) (j : Proves R (.plain A.kont :: Γ) c) :
    Proves R Γ (save Γ A b c) :=
  .make (h.raise.arrange (Covers.add _ _)) j

theorem cut_ok (h : Proves R (.plain A.kont :: Γ) a) (j : Proves R (.plain A :: Γ) b) :
    Proves R Γ (cut Γ A a b) := save_ok j h

theorem right_ok (h : Proves R (sources A B Γ) b) :
    Proves R (.plain (kont (neg A B)) :: Γ) (right Γ A B b) :=
  .make (h.arrange (Covers.add3 _ _ _)) (identity_ok List.mem_cons_self
    (List.mem_cons_of_mem _ List.mem_cons_self))

theorem left_ok (h : Proves R (.plain (kont (A.inst p)) :: Γ) a)
    (j : Proves R (.plain (kont (B.inst p)) :: Γ) b) :
    Proves R (.plain (neg A B) :: Γ) (left Γ A B p a b) := by
  refine save_ok (save_ok ?_ (j.arrange (Covers.add2 _ _ _))) (h.arrange (Covers.add _ _))
  exact (Proves.call p).arrange (by simp [Covers])

theorem identity_max (Γ : Ctx) (A : Source) : (identity Γ A).maxRow = 0 := rfl

theorem save_max (Γ : Ctx) (A : Source) (b c : Code) :
    (save Γ A b c).maxRow = max (A.rank + 2) (max b.maxRow c.maxRow) := by
  rw [save,maxRow,arrange_max,maxRow_sub,show neg A.up truth = A.kont from rfl,rank_kont]

theorem cut_max (Γ : Ctx) (A : Source) (a b : Code) :
    (cut Γ A a b).maxRow = max (A.rank + 2) (max b.maxRow a.maxRow) := save_max _ _ _ _

theorem right_max (Γ : Ctx) (A B : Source) (b : Code) :
    (right Γ A B b).maxRow = max ((neg A B).rank+1) b.maxRow := by
  simp only [right,maxRow,arrange_max,identity_max,Nat.max_zero]

theorem left_max (Γ : Ctx) (A B : Source) (p : PairArg Unit) (a b : Code) :
    (left Γ A B p a b).maxRow = max ((neg A B).rank+1) (max a.maxRow b.maxRow) := by
  simp only [left, save_max, arrange_max, maxRow, inst, rank_sub, rank]
  omega

end Code
end FiniteCopy
