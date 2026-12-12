import PivotNames

/-! Interfaces of ordinary arguments and of the special declaration slots. -/
namespace FiniteCopy

variable {α : Type}

def PairArg.numberOnly (t : Term) : PairArg Unit := ⟨t, .const ()⟩
def PairArg.dummy : PairArg Unit := numberOnly (.lit 0)

def Term.succ (t : Term) : Term := .app 0 t (.lit 0)

theorem Term.ground_succ (t : Term) (L : Language) (E : Env) :
    t.succ.ground L E = t.ground L E + 1 := rfl

theorem PairArg.numberOnly_ground (t : Term) (L : Language) (E : Env) :
    (numberOnly t).ground L E = .atNum (t.ground L E) := rfl

theorem Term.ground_sub (t : Term) (p : PairArg Unit) (L : Language) (E : Env) :
    (t.sub (Sub.single p).num).ground L E = t.ground L (p.ground L E :: E) := by
  induction t with
  | lit => rfl
  | var i => cases i <;> rfl
  | app k a b ih jh =>
    change L.eval k ((a.sub (Sub.single p).num).ground L E)
      ((b.sub (Sub.single p).num).ground L E) = _
    rw [ih, jh]
    rfl

theorem Term.ground_bump (t : Term) (p : Param) (L : Language) (E : Env) :
    t.bump.ground L (p :: E) = t.ground L E := by
  induction t with
  | lit | var => rfl
  | app k a b ih jh =>
    change L.eval k (a.bump.ground L (p :: E)) (b.bump.ground L (p :: E)) = _
    rw [ih, jh]
    rfl

theorem SetExp.ground_bump (x : SetExp Unit) (p : Param) (E : Env) :
    x.bump.ground (p :: E) = x.ground E := by cases x <;> rfl

theorem SetExp.ground_move (x : SetExp Unit) (E : Env) (f : Nat → Nat) :
    x.ground (E.move f) = (x.ground E).move f := by
  cases x with
  | const => rfl
  | var i => rw [ground, ground, Env.move_lookup]; rfl

theorem SetExp.before {E : Env} {y : Nat} (x : SetExp Unit) (h : E.Before y) :
    (x.ground E).Before y := by
  cases x with
  | const => trivial
  | var i => exact h.lookup i

theorem Formula.family_up (A : Source) (L : Language) (E : Env) :
    A.up.family L E = (A.gr L E).up := by
  rw [family, sub_up, up, norm_rename _ _ (show (Sub.wk Name).Renaming from fun i => ⟨i+1,rfl⟩)]
  rfl

theorem Formula.family_wk (D : Source) (p : Param) (L : Language) (E : Env) :
    (D.sub (Sub.wk Unit).lift).family L (p :: E) = D.family L E := by
  rw [family, sub_sub, Sub.lift_comp, Env.values_cons, Sub.wk_put, family]

theorem Formula.inst_number (D : Source) (t : Term) (L : Language) (E : Env) :
    (D.inst (.numberOnly t)).gr L E = (D.family L E).atArg L (.atNum (t.ground L E)) := by
  rw [inst_gr, family_at]
  rfl

namespace Slot

/-- Color in the graph implementation. Physical color zero has index one. -/
def row : Slot α → Nat
  | .plain A => A.rank+1
  | .marker _ D => D.rank+3

def up : Slot α → Slot α
  | .plain A => .plain A.up
  | .marker x D => .marker x.bump (D.sub (Sub.wk α).lift)

def gr (L : Language) (E : Env) : Slot Unit → Slot Name
  | .plain A => .plain (A.gr L E)
  | .marker x D => .marker (.const (x.ground E)) (D.family L E)

def move (f : Nat → Nat) : Slot Name → Slot Name
  | .plain A => .plain (A.move f)
  | .marker x D => .marker (x.sub (formMove f)) (D.move f)

theorem gr_up (s : Slot Unit) (p : Param) (L : Language) (E : Env) :
    s.up.gr L (p :: E) = s.gr L E := by
  cases s with
  | plain => rw [up, gr, gr, Formula.up_gr]
  | marker => rw [up, gr, gr, SetExp.ground_bump, Formula.family_wk]

theorem gr_move (s : Slot Unit) (f : Nat → Nat) (L : Language) (E : Env) :
    s.gr L (E.move f) = (s.gr L E).move f := by
  cases s with
  | plain => rw [gr, gr, move, Formula.gr_move]
  | marker => rw [gr, gr, move, Formula.family_move, SetExp.ground_move]; rfl

theorem row_gr (s : Slot Unit) (L : Language) (E : Env) :
    (s.gr L E).row = s.row := by
  cases s with
  | plain => rw [gr, row, row, Formula.gr_rank]
  | marker => rw [gr, row, row, Formula.family_rank]

theorem row_move (s : Slot Name) (f : Nat → Nat) : (s.move f).row = s.row := by
  cases s <;> simp only [move, row, Formula.move_rank]

end Slot

def raiseCtx (Γ : Ctx) : Ctx := Γ.map Slot.up

def newMarker (D : Source) : Slot Unit := .marker (.var 0) (D.sub (Sub.wk Unit).lift)

theorem newMarker_gr (D : Source) (p : Param) (L : Language) (E : Env) :
    (newMarker D).gr L (p :: E) = .marker (.const p.set) (D.family L E) := by
  rw [newMarker, Slot.gr, Formula.family_wk]
  rfl

def width : Ctx → Nat
  | [] => 0
  | s::Γ => max s.row (width Γ)

theorem width_raise (Γ : Ctx) : width (raiseCtx Γ) = width Γ := by
  induction Γ with
  | nil => rfl
  | cons s Γ ih =>
    change max s.up.row (width (raiseCtx Γ)) = max s.row (width Γ)
    rw [ih]
    cases s <;> simp only [Slot.up, Slot.row, Formula.up, Formula.rank_sub]

end FiniteCopy
