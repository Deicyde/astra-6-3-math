import Init

/-! First-order syntax for a negative calculus. A parameter is a number and
a set at once. Ignoring one component gives the ordinary single-sort binder.
The two arguments of 'neg' are bound by the same parameter.

Set constants in the source have type Unit (the external set only).
Run-time declarations carry column names, which the source cannot forge. -/
namespace FiniteCopy

inductive Name where
  | ext
  | decl (position : Nat)
  deriving Repr, DecidableEq, Inhabited

inductive Term where
  | lit (n : Nat)
  | var (i : Nat)
  | app (op : Nat) (x y : Term)
  deriving Repr, DecidableEq

inductive SetExp (α : Type) where
  | var (i : Nat)
  | const (a : α)
  deriving Repr, DecidableEq

structure PairArg (α : Type) where
  number : Term
  set : SetExp α
  deriving Repr, DecidableEq

structure Sub (α β : Type) where
  cn : α → β
  num : Nat → Term
  set : Nat → SetExp β

inductive Formula (α : Type) where
  | eqn (x y : Term)
  | mem (x : Term) (Y : SetExp α)
  | neg (x y : Formula α)
  deriving Repr, DecidableEq

/-- Declaration families are stored under a single additional pair binder. -/
inductive Slot (α : Type) where
  | plain (A : Formula α)
  | marker (arg : SetExp α) (D : Formula α)
  deriving Repr, DecidableEq

abbrev Context (α : Type) := List (Slot α)
abbrev Source := Formula Unit
abbrev Ground := Formula Name
abbrev Ctx := Context Unit

variable {α β γ : Type}

def Term.sub (s : Nat → Term) : Term → Term
  | .lit n => .lit n
  | .var n => s n
  | .app op x y => .app op (x.sub s) (y.sub s)

def Term.bump (x : Term) : Term := x.sub (fun i => .var (i+1))

def SetExp.sub (s : Sub α β) : SetExp α → SetExp β
  | .var n => s.set n
  | .const a => .const (s.cn a)

def SetExp.bump : SetExp α → SetExp α
  | .var i => .var (i+1)
  | .const a => .const a

def PairArg.sub (s : Sub α β) (a : PairArg α) : PairArg β :=
  ⟨a.number.sub s.num, a.set.sub s⟩

namespace Sub

def rename (f : α → β) : Sub α β := ⟨f, Term.var, SetExp.var⟩

def wk (α : Type) : Sub α α :=
  ⟨id, fun i => .var (i+1), fun i => .var (i+1)⟩

def put (p : PairArg β) (s : Sub α β) : Sub α β :=
  ⟨s.cn, fun i => match i with | 0 => p.number | n+1 => s.num n,
    fun i => match i with | 0 => p.set | n+1 => s.set n⟩

def single (p : PairArg α) : Sub α α := put p (rename id)

def lift (s : Sub α β) : Sub α β :=
  ⟨s.cn, fun i => match i with | 0 => .var 0 | n+1 => (s.num n).bump,
    fun i => match i with | 0 => .var 0 | n+1 => (s.set n).bump⟩

def comp (s : Sub α β) (t : Sub β γ) : Sub α γ :=
  ⟨t.cn ∘ s.cn, fun i => (s.num i).sub t.num, fun i => (s.set i).sub t⟩

theorem ext {s t : Sub α β} (a : ∀ i, s.cn i = t.cn i)
    (b : ∀ i, s.num i = t.num i) (c : ∀ i, s.set i = t.set i) : s = t := by
  cases s
  cases t
  rw [Sub.mk.injEq]
  exact ⟨funext a, funext b, funext c⟩

theorem rename_lift (f : α → β) : (rename f).lift = rename f := by
  apply ext
  · intro; rfl
  all_goals intro i; cases i <;> rfl

end Sub

theorem Term.sub_sub (s t : Nat → Term) (x : Term) :
    (x.sub s).sub t = x.sub (fun i => (s i).sub t) := by
  induction x with
  | lit | var => rfl
  | app op x y ih jh => simp only [sub, ih, jh]

theorem Term.sub_id (x : Term) : x.sub .var = x := by
  induction x with
  | lit | var => rfl
  | app op x y ih jh => simp only [sub, ih, jh]

theorem SetExp.sub_sub (s : Sub α β) (t : Sub β γ) (x : SetExp α) :
    (x.sub s).sub t = x.sub (s.comp t) := by cases x <;> rfl

theorem Term.bump_lift (s : Sub α β) (x : Term) :
    x.bump.sub s.lift.num = (x.sub s.num).bump := by
  unfold bump
  rw [sub_sub, sub_sub]
  rfl

theorem SetExp.bump_lift (s : Sub α β) (x : SetExp α) :
    x.bump.sub s.lift = (x.sub s).bump := by cases x <;> rfl

theorem Sub.lift_comp (s : Sub α β) (t : Sub β γ) :
    s.lift.comp t.lift = (s.comp t).lift := by
  apply ext
  · intro; rfl
  · rintro (_|i)
    · rfl
    exact Term.bump_lift t (s.num i)
  rintro (_|i)
  · rfl
  exact SetExp.bump_lift t (s.set i)

theorem Sub.wk_put (p : PairArg β) (s : Sub α β) :
    (wk α).comp (put p s) = s := by
  exact ext (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem Term.bump_put (s : Sub α β) (p : PairArg β) (x : Term) :
    x.bump.sub (Sub.put p s).num = x.sub s.num := by
  rw [bump, sub_sub]
  rfl

theorem SetExp.bump_put (s : Sub α β) (p : PairArg β) (x : SetExp α) :
    x.bump.sub (Sub.put p s) = x.sub s := by cases x <;> rfl

theorem Sub.lift_single (s : Sub α β) (p : PairArg β) :
    s.lift.comp (single p) = put p s := by
  apply ext
  · intro; rfl
  · rintro (_|i)
    · rfl
    change (s.num i).bump.sub (put p (rename id)).num = s.num i
    rw [Term.bump_put]
    exact Term.sub_id _
  rintro (_|i)
  · rfl
  change (s.set i).bump.sub (put p (rename id)) = s.set i
  rw [SetExp.bump_put]
  cases s.set i <;> rfl

theorem Sub.single_comp (s : Sub α β) (p : PairArg α) :
    (single p).comp s = put (p.sub s) s := by
  apply ext
  · intro; rfl
  all_goals intro i; cases i <;> rfl

theorem Sub.wk_lift (s : Sub α β) : (wk α).comp s.lift = s.comp (wk β) := by
  apply ext
  · intro; rfl
  · intro; rfl
  intro i
  change (s.set i).bump = (s.set i).sub (wk _)
  cases s.set i <;> rfl

namespace Formula

def rank : Formula α → Nat
  | .eqn .. | .mem .. => 0
  | .neg A B => max A.rank B.rank + 1

def sub (s : Sub α β) : Formula α → Formula β
  | .eqn x y => .eqn (x.sub s.num) (y.sub s.num)
  | .mem x Y => .mem (x.sub s.num) (Y.sub s)
  | .neg x y => .neg (x.sub s.lift) (y.sub s.lift)

def up (A : Formula α) : Formula α := A.sub (Sub.wk α)

def truth : Formula α := .eqn (.lit 0) (.lit 0)

def kont (A : Formula α) : Formula α := .neg A.up truth

def inst (A : Formula α) (p : PairArg α) : Formula α := A.sub (Sub.single p)

theorem rank_sub (s : Sub α β) (A : Formula α) : (A.sub s).rank = A.rank := by
  induction A generalizing s with
  | eqn | mem => rfl
  | neg A B ia ib => simp only [sub, rank, ia, ib]

theorem rank_kont (A : Formula α) : A.kont.rank = A.rank+1 := by
  simp only [kont, rank, up, rank_sub, truth, Nat.max_zero]

theorem sub_sub (s : Sub α β) (t : Sub β γ) (A : Formula α) :
    (A.sub s).sub t = A.sub (s.comp t) := by
  induction A generalizing s t with
  | eqn => simp only [sub, Term.sub_sub, Sub.comp]
  | mem => simp only [sub, Term.sub_sub, SetExp.sub_sub, Sub.comp]
  | neg A B ia ib => simp only [sub, ia, ib, Sub.lift_comp]

theorem sub_id (A : Formula α) : A.sub (Sub.rename id) = A := by
  induction A with
  | eqn => simp only [sub, Sub.rename, Term.sub_id]
  | mem x Y => cases Y <;> simp only [sub, Sub.rename, Term.sub_id] <;> rfl
  | neg A B ia ib => simp only [sub, Sub.rename_lift, ia, ib]

theorem up_put (A : Formula α) (p : PairArg β) (s : Sub α β) :
    A.up.sub (Sub.put p s) = A.sub s := by rw [up, sub_sub, Sub.wk_put]

theorem up_inst (A : Formula α) (p : PairArg α) : A.up.inst p = A := by
  rw [inst, Sub.single, up_put, sub_id]

theorem sub_up (A : Formula α) (s : Sub α β) :
    A.up.sub s.lift = (A.sub s).up := by rw [up, up, sub_sub, sub_sub, Sub.wk_lift]

theorem kont_sub (A : Formula α) (s : Sub α β) : A.kont.sub s = (A.sub s).kont := by
  rw [kont, sub, sub_up]
  rfl

end Formula

end FiniteCopy
