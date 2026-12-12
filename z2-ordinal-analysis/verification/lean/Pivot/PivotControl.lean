import PivotOpening

/-! A control register and the tests for entering it. The only incoming data
are an integer and the previous history. No branch of an infinite tree is an input. -/
namespace FiniteCopy
open Formula Challenge

inductive Control where
  | boot (c : Code)
  | run (E : Env) (xs : Refs) (c : Code)
  | drive (w : Nat)
  | ask (n f : Nat)
  | send (f : Nat) (p : Param) (x y : Nat)
  deriving Repr

def Control.grade : Control → Nat
  | .boot c => max 1 c.grade + 1
  | .run _ _ c => c.grade
  | .drive _ => 1
  | .ask .. | .send .. => 0

def Body.enter (p : Param) (x y : Nat) : Body → Control
  | .bind _ _ _ E xs c => .run (p::E) (x::y::xs) c
  | .unary _ _ E xs c => .run E (x::xs) c
  | .root => .drive x
  | .oracle => .ask p.num y

theorem Body.enter_grade (d : Body) (p : Param) (x y : Nat) :
    (d.enter p x y).grade = d.grade := by cases d <;> rfl

inductive Ready (T : Task) (M : Board) : Control → Prop where
  | boot {c : Code} (proof : Proves T.arith (context T.testId) c)
      (size : c.maxRow < T.colors) : Ready T M (.boot c)
  | run {Γ : Ctx} {E : Env} {xs : Refs} {c : Code} (earlier : E.Before M.last)
      (args : Values T M M.last E Γ xs) (proof : Proves T.arith Γ c)
      (size : c.maxRow < T.colors) : Ready T M (.run E xs c)
  | drive {w} (value : Available T M M.last (.plain (word T.testId)) w) :
      Ready T M (.drive w)
  | ask {n f} (known : M.hist.Known n)
      (value : Available T M M.last (.plain (request T.testId n)) f) :
      Ready T M (.ask n f)
  | send {A B : Ground} {p : Param} {f x y} (early : p.set.Before M.last)
      (callee : Available T M M.last (.plain (.neg A B)) f)
      (left : Available T M M.last (.plain (A.atArg T.lang p)) x)
      (right : Available T M M.last (.plain (B.atArg T.lang p)) y) :
      Ready T M (.send f p x y)

variable {T : Task} {M : Board} {c : Control} {i x y f : Nat}
  {p : Param} {A B : Ground} {d : Body}

theorem Body.Checked.enter (ok : d.Checked T M M.last) (ty : d.type T = .neg A B)
    (early : p.set.Before M.last)
    (left : Available T M M.last (.plain (A.atArg T.lang p)) x)
    (right : Available T M M.last (.plain (B.atArg T.lang p)) y) :
    Ready T M (d.enter p x y) := by
  cases d with
  | bind Γ U V E xs b =>
    rw [type, gr_neg] at ty
    obtain ⟨rfl,rfl⟩ := Formula.neg.inj ty
    rw [family_at] at left right
    rw [Checked] at ok
    exact .run (ok.1.push early) (.cons (s := .plain U) left
      (.cons (s := .plain V) right (ok.2.1.raise p))) ok.2.2.1 ok.2.2.2
  | unary Γ U E xs b =>
    rw [type, kont] at ty
    obtain ⟨rfl,rfl⟩ := Formula.neg.inj ty
    rw [up_at, gr_norm] at left
    rw [Checked] at ok
    exact .run ok.1 (.cons (s := .plain U) left ok.2.1) ok.2.2.1 ok.2.2.2
  | root =>
    rw [type, kont] at ty
    obtain ⟨rfl,rfl⟩ := Formula.neg.inj ty
    rw [up_at, word_norm] at left
    exact .drive left
  | oracle =>
    rw [type, Challenge.oracle] at ty
    obtain ⟨rfl,rfl⟩ := Formula.neg.inj ty
    rw [h_left] at left
    rw [h_right] at right
    exact .ask left.known right

/-- The first reading of a pending question can use the letter just received. -/
def Control.prepare (u : History) : Control → Control
  | .ask n f => .send f (.atNum (u.reply n)) 0 0
  | x => x

def Control.Now : Control → Prop
  | .ask .. => False
  | _ => True

theorem Control.prepared (c : Control) (u : History) : (c.prepare u).Now := by
  cases c <;> trivial

theorem Control.grade_prepare (c : Control) (u : History) :
    (c.prepare u).grade = c.grade := by cases c <;> rfl

theorem Ready.prepare (rd : Ready T M c) (ok : M.Checked T)
    (legal : M.hist.Admits T.lang T.testId i) :
    Ready T (M.receive T.lang i) (c.prepare (M.hist.push T.lang i)) := by
  have a := (M.receive_inclusion T.lang i).access (Nat.le_refl _) T.colors
  cases rd with
  | boot h size => exact .boot h size
  | run h v pr sz => exact .run h (v.keep a) pr sz
  | drive val => exact .drive (val.keep a)
  | send early callee l r => exact .send early (callee.keep a) (l.keep a) (r.keep a)
  | @ask n f known value =>
    obtain ⟨eq,seen⟩ := ok.history.reply_ok legal known
    refine .send (A := jLeft T.testId n) (B := jRight n) (by trivial)
      (value.keep a) ?_ ?_
    · rw [j_left]
      change Available _ _ _ (.plain (.eqn (.lit (T.lang.test T.testId
        (T.lang.append n ((M.hist.push T.lang i).reply n)))) (.lit 1))) _
      rw [eq]
      exact .eqn _ (Nat.zero_le _)
    rw [j_right]
    exact .external (Nat.zero_le _) seen

structure Effect where
  request : Action
  write : Nat → Cell
  control : Control

def Effect.out (a : Effect) (M : Board) : Board := M.after a.request a.write

structure Effect.Valid (T : Task) (M : Board) (a : Effect) : Prop where
  move : a.request.Valid M.graph
  table : (a.out M).Checked T
  entry : Ready T (a.out M) a.control
  room : (a.out M).graph.Room T.colors (a.out M).last a.control.grade

end FiniteCopy
