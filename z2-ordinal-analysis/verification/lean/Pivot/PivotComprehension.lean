import PivotConnectives

/-! Ordinary comprehension as a derived rule, with an explicit bound on its
cost. The quantifier attached to F and G ignores its set component. -/
namespace FiniteCopy
open Formula

namespace Comprehension

def v := Term.var 0

def raised (D : Source) := D.sub (Sub.wk Unit).lift

def instanceAt (D : Source) := (raised (raised D)).inst (.numberOnly v)

def member : Source := .mem v (.var 1)

def forward (D : Source) := neg member (kont (instanceAt D))

def backward (D : Source) := neg (instanceAt D) (kont member)

def premise (Γ : Ctx) (D : Source) : Ctx :=
  .plain (forward D) :: .plain (backward D) :: raiseCtx Γ

def key (D : Source) : Slot Unit := .marker (.var 1) (raised (raised D))

theorem key_up (D : Source) : (newMarker D).up = key D := rfl

/-- Under the two fresh binders the numerical variable at position zero
is used, and neither set position zero nor position one can occur in D. -/
theorem instance_gr (D : Source) (L : Language) (p q : Param) (E : Env) :
    (instanceAt D).gr L (p::q::E) = D.gr L (.atNum p.num::E) := by
  rw [instanceAt, inst_number, raised, family_wk, raised, family_wk, family_at]
  rfl

theorem instance_rank (D : Source) : (instanceAt D).rank = D.rank := by
  simp only [instanceAt, raised, inst, rank_sub]

theorem forward_rank (D : Source) : (forward D).rank = D.rank+2 := by
  simp only [forward,rank,member,rank_kont,instance_rank,Nat.zero_max]

theorem backward_rank (D : Source) : (backward D).rank = max D.rank 1+1 := by
  simp only [backward,rank,member,rank_kont,instance_rank]

def takeOut (Γ : Ctx) (D : Source) :=
  (Code.unpack v).arrange
    (sources member (kont (instanceAt D)) (newMarker D :: raiseCtx Γ))
    [key D, .plain member, .plain (kont (instanceAt D))]

def putIn (Γ : Ctx) (D : Source) :=
  let P := [key D, Slot.plain (instanceAt D), Slot.plain (kont member)]
  (Code.pack v (Code.identity (.plain member :: P) member)).arrange
    (sources (instanceAt D) (kont member)
      (.plain (forward D) :: newMarker D :: raiseCtx Γ)) P

def build (Γ : Ctx) (D : Source) (b : Code) :=
  let Δ := newMarker D :: raiseCtx Γ
  let Θ := Slot.plain (forward D) :: Δ
  Code.declare D (Code.make Δ member (kont (instanceAt D)) (takeOut Γ D)
    (Code.make Θ (instanceAt D) (kont member) (putIn Γ D)
      (b.arrange (.plain (backward D) :: Θ) (premise Γ D))))

variable {R : Arithmetic} {Γ : Ctx} {D : Source} {b : Code}

theorem takeOut_ok (Γ : Ctx) (D : Source) :
    Proves R (sources member (kont (instanceAt D)) (newMarker D :: raiseCtx Γ))
      (takeOut Γ D) := by
  exact (Proves.unpack (X := .var 1) (D := raised (raised D)) v).arrange
    (by simp [Covers,sources,show ∀ u v, raiseCtx (u::v) = u.up :: raiseCtx v from
      fun _ _ => rfl, key_up, key, member, instanceAt])

theorem putIn_ok (Γ : Ctx) (D : Source) :
    Proves R (sources (instanceAt D) (kont member)
      (.plain (forward D) :: newMarker D :: raiseCtx Γ)) (putIn Γ D) := by
  apply Proves.arrange
  · exact .pack (X := .var 1) (D := raised (raised D))
      (Code.identity_ok List.mem_cons_self (by simp [member]))
  simp [Covers,sources,show ∀ u v, raiseCtx (u::v) = u.up :: raiseCtx v from
    fun _ _ => rfl, key_up]

theorem build_ok (h : Proves R (premise Γ D) b) : Proves R Γ (build Γ D b) := by
  refine .declare (.make (takeOut_ok _ _) (.make (putIn_ok _ _) (h.arrange ?_)))
  intro s hs
  unfold premise at hs
  rcases List.mem_cons.mp hs with rfl|hs
  · exact .inl (List.mem_cons_of_mem _ List.mem_cons_self)
  rcases List.mem_cons.mp hs with rfl|hs
  · exact .inl List.mem_cons_self
  exact .inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))

theorem build_max (Γ : Ctx) (D : Source) (b : Code) :
    (build Γ D b).maxRow = max (D.rank+3) b.maxRow := by
  simp only [build, takeOut, putIn, Code.maxRow, Code.arrange_max, Code.identity_max]
  rw [←forward, ←backward, forward_rank, backward_rank]
  omega

end Comprehension
end FiniteCopy
