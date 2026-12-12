import PivotSyntax

/-! Normalization of the numerical part of an open formula.  A quantified
argument is specialized by finite substitution followed by normalization. -/
namespace FiniteCopy

/-- The distinguished binary operations are append and the tree test.
Other fixed numerical symbols can be supplied by the last field. -/
structure Language where
  append : Nat → Nat → Nat
  test : Nat → Nat → Nat
  aux : Nat → Nat → Nat → Nat

def Language.eval (L : Language) : Nat → Nat → Nat → Nat
  | 0, n, _ => n+1
  | 1, n, m => n+m
  | 2, n, m => n*m
  | 3, n, m => L.append n m
  | 4, n, m => L.test n m
  | k+5, n, m => L.aux k n m

structure Param where
  num : Nat
  set : Name
  deriving Repr, DecidableEq, Inhabited

def Param.term (p : Param) : PairArg Name := ⟨.lit p.num, .const p.set⟩
def Param.atNum (n : Nat) : Param := ⟨n, .ext⟩

abbrev Env := List Param

def Env.lookup (E : Env) (i : Nat) : Param := E[i]?.getD (.atNum 0)

def Env.values (E : Env) : Sub Unit Name :=
  ⟨fun _ => .ext, fun i => .lit (E.lookup i).num, fun i => .const (E.lookup i).set⟩

theorem Env.values_cons (E : Env) (p : Param) :
    Env.values (p :: E) = Sub.put p.term E.values := by
  apply Sub.ext
  · intro; rfl
  all_goals intro i; cases i <;> rfl

variable {α β : Type}

namespace Term

def eval (L : Language) (v : Nat → Nat) : Term → Nat
  | .lit n => n
  | .var n => v n
  | .app k x y => L.eval k (x.eval L v) (y.eval L v)

def ground (t : Term) (L : Language) (E : Env) := t.eval L (fun i => (E.lookup i).num)

def form (L : Language) (k : Nat) : Term → Term → Term
  | .lit m, .lit n => .lit (L.eval k m n)
  | x, y => .app k x y

def norm (L : Language) : Term → Term
  | .lit n => .lit n
  | .var i => .var i
  | .app k x y => form L k (x.norm L) (y.norm L)

theorem norm_after (L : Language) (s : Nat → Term) (x : Term) :
    ((x.norm L).sub s).norm L = (x.sub s).norm L := by
  have step (k : Nat) (u v : Term) :
      ((form L k u v).sub s).norm L = form L k ((u.sub s).norm L) ((v.sub s).norm L) := by
    cases u <;> cases v <;> rfl
  induction x with
  | lit | var => rfl
  | app k x y ih jh =>
    rw [norm, step, ih, jh, sub, norm]

theorem norm_ground (L : Language) (E : Env) (x : Term) :
    (x.sub E.values.num).norm L = .lit (x.ground L E) := by
  induction x with
  | lit | var => rfl
  | app k x y ih jh => rw [sub, norm, ih, jh]; rfl

theorem norm_bump (L : Language) (x : Term) : x.bump.norm L = (x.norm L).bump := by
  have step (k : Nat) (u v : Term) : form L k u.bump v.bump = (form L k u v).bump := by
    cases u <;> cases v <;> rfl
  induction x with
  | lit | var => rfl
  | app k x y ih jh =>
    change (app k x.bump y.bump).norm L = _
    rw [norm, ih, jh, step, norm]

theorem norm_congr {s t : Nat → Term} {L : Language}
    (h : ∀ i, (s i).norm L = (t i).norm L) (x : Term) :
    (x.sub s).norm L = (x.sub t).norm L := by
  induction x with
  | lit => rfl
  | var i => exact h i
  | app k x y ih jh => rw [sub, sub, norm, norm, ih, jh]

end Term

def SetExp.ground (x : SetExp Unit) (E : Env) : Name := match x with
  | .var n => (E.lookup n).set
  | .const _ => .ext

theorem SetExp.sub_ground (E : Env) (x : SetExp Unit) :
    x.sub E.values = .const (x.ground E) := by cases x <;> rfl

def PairArg.ground (p : PairArg Unit) (L : Language) (E : Env) : Param :=
  ⟨p.number.ground L E, p.set.ground E⟩

def Sub.Agree (L : Language) (s t : Sub α β) : Prop :=
  s.cn = t.cn ∧ (∀ i, (s.num i).norm L = (t.num i).norm L) ∧ s.set = t.set

theorem Sub.Agree.lift {s t : Sub α β} {L : Language} (e : Agree L s t) :
    Agree L s.lift t.lift := by
  refine ⟨e.1, ?_, ?_⟩
  · rintro (_|i)
    · rfl
    change (s.num i).bump.norm L = (t.num i).bump.norm L
    rw [Term.norm_bump, Term.norm_bump, e.2.1]
  funext i
  cases i with
  | zero => rfl
  | succ i => exact congrArg SetExp.bump (congrFun e.2.2 i)

theorem Sub.ground_agree (L : Language) (E : Env) (p : PairArg Unit) :
    Agree L (Sub.put (p.sub E.values) E.values) (Env.values (p.ground L E :: E)) := by
  rw [Env.values_cons]
  refine ⟨rfl, ?_, ?_⟩
  · rintro (_|i)
    · exact Term.norm_ground L E p.number
    rfl
  funext i
  cases i
  · exact SetExp.sub_ground E p.set
  rfl

namespace Formula

def norm (L : Language) : Formula α → Formula α
  | .eqn x y => .eqn (x.norm L) (y.norm L)
  | .mem x y => .mem (x.norm L) y
  | .neg x y => .neg (x.norm L) (y.norm L)

def gr (A : Source) (L : Language) (E : Env) : Ground :=
  (A.sub E.values).norm L

def family (A : Source) (L : Language) (E : Env) : Ground :=
  (A.sub E.values.lift).norm L

def atArg (A : Ground) (L : Language) (p : Param) : Ground :=
  (A.inst p.term).norm L

theorem norm_rank (A : Formula α) (L : Language) : (A.norm L).rank = A.rank := by
  induction A with
  | eqn | mem => rfl
  | neg A B ih jh => simp only [norm, rank, ih, jh]

theorem gr_rank (A : Source) (L : Language) (E : Env) : (A.gr L E).rank = A.rank := by
  rw [gr, norm_rank, rank_sub]

theorem family_rank (A : Source) (L : Language) (E : Env) : (A.family L E).rank = A.rank := by
  rw [family, norm_rank, rank_sub]

theorem atArg_rank (A : Ground) (L : Language) (p : Param) :
    (A.atArg L p).rank = A.rank := by rw [atArg, norm_rank, inst, rank_sub]

theorem norm_after (A : Formula α) (L : Language) (s : Sub α β) :
    ((A.norm L).sub s).norm L = (A.sub s).norm L := by
  induction A generalizing s with
  | eqn | mem => simp only [sub, norm, Term.norm_after]
  | neg A B ih jh => simp only [sub, norm, ih, jh]

theorem norm_congr {s t : Sub α β} {L : Language} (e : Sub.Agree L s t)
    (A : Formula α) : (A.sub s).norm L = (A.sub t).norm L := by
  induction A generalizing s t with
  | eqn => simp only [sub, norm, Term.norm_congr e.2.1]
  | mem x y =>
    have sy : y.sub s = y.sub t := by
      cases y with
      | const u => exact congrArg SetExp.const (congrFun e.1 u)
      | var i => exact congrFun e.2.2 i
    simp only [sub, norm, Term.norm_congr e.2.1, sy]
  | neg A B ih jh => simp only [sub, norm, ih e.lift, jh e.lift]

theorem inst_gr (A : Source) (p : PairArg Unit) (L : Language) (E : Env) :
    (A.inst p).gr L E = A.gr L (p.ground L E :: E) := by
  rw [gr, inst, sub_sub, Sub.single_comp]
  exact norm_congr (Sub.ground_agree L E p) _

theorem family_at (A : Source) (p : Param) (L : Language) (E : Env) :
    (A.family L E).atArg L p = A.gr L (p :: E) := by
  rw [atArg, family, inst, norm_after, sub_sub, Sub.lift_single, gr, Env.values_cons]

theorem up_gr (A : Source) (p : Param) (L : Language) (E : Env) :
    A.up.gr L (p :: E) = A.gr L E := by
  rw [gr, Env.values_cons, up_put, gr]

theorem gr_eqn (t u : Term) (L : Language) (E : Env) :
    (eqn t u).gr L E = .eqn (.lit (t.ground L E)) (.lit (u.ground L E)) := by
  simp only [gr, sub, norm, Term.norm_ground]

theorem gr_mem (t : Term) (x : SetExp Unit) (L : Language) (E : Env) :
    (mem t x).gr L E = .mem (.lit (t.ground L E)) (.const (x.ground E)) := by
  simp only [gr, sub, norm, Term.norm_ground, SetExp.sub_ground]

theorem gr_neg (A B : Source) (L : Language) (E : Env) :
    (neg A B).gr L E = .neg (A.family L E) (B.family L E) := rfl

end Formula
end FiniteCopy
