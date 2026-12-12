import PivotCode

/-! A pathlessness formula, and finite replies using only the letters
already received. No assumption of injectivity of the number coding is needed. -/
namespace FiniteCopy

namespace Challenge

open Formula
variable {α : Type}

def add (x i : Term) : Term := .app 3 x i
def legal (e : Nat) (x : Term) : Formula α := .eqn (.app 4 (.lit e) x) (.lit 1)

/-- No legal extension of x in Y. The outer parameters are (x,_), (_,Y). -/
def jBody (e : Nat) : Formula α :=
  .neg (legal e (add (.var 1) (.var 0))) (.mem (add (.var 1) (.var 0)) (.var 2))

def hBody (e : Nat) : Formula α := .neg (.mem (.var 0) (.var 1)) (jBody e)

/-- No set containing zero is closed under taking some legal child. -/
def word (e : Nat) : Formula α := .neg (.mem (.lit 0) (.var 0)) (hBody e)

def context (e : Nat) : Ctx := [.plain (kont (word e))]

def receipt (x : Nat) : Ground := .mem (.lit x) (.const .ext)

def jLeft (e x : Nat) : Ground := legal e (add (.lit x) (.var 0))
def jRight (x : Nat) : Ground := .mem (add (.lit x) (.var 0)) (.const .ext)
def request (e x : Nat) : Ground := .neg (jLeft e x) (jRight x)
def hLeft : Ground := .mem (.var 0) (.const .ext)
def hRight (e : Nat) : Ground :=
  .neg (legal e (add (.var 1) (.var 0))) (.mem (add (.var 1) (.var 0)) (.const .ext))
def oracle (e : Nat) : Ground := .neg hLeft (hRight e)

theorem word_gr (e : Nat) (L : Language) (E : Env) : (word e).gr L E = word e := rfl
theorem word_move (e : Nat) (f : Nat → Nat) : (word e).move f = word e := rfl
theorem oracle_move (e : Nat) (f : Nat → Nat) : (oracle e).move f = oracle e := rfl
theorem word_norm (e : Nat) (L : Language) : (word e : Ground).norm L = word e := rfl
theorem word_rank (e : Nat) : (word e : Formula α).rank = 3 := rfl
theorem oracle_rank (e : Nat) : (oracle e).rank = 2 := rfl

theorem start_left (p : Param) (L : Language) :
    (mem (.lit 0) (.var 0)).atArg L p = mem (.lit 0) (.const p.set) := rfl
theorem start_right (e : Nat) (L : Language) :
    (hBody e).atArg L (.atNum 0) = oracle e := rfl
theorem h_left (p : Param) (L : Language) :
    hLeft.atArg L p = receipt p.num := rfl
theorem h_right (e : Nat) (p : Param) (L : Language) :
    (hRight e).atArg L p = request e p.num := rfl
theorem j_left (e x : Nat) (p : Param) (L : Language) :
    (jLeft e x).atArg L p = .eqn (.lit (L.test e (L.append x p.num))) (.lit 1) := rfl
theorem j_right (x : Nat) (p : Param) (L : Language) :
    (jRight x).atArg L p = receipt (L.append x p.num) := rfl

end Challenge

structure History where
  current : Nat
  sent : List (Nat × Nat)
  deriving Repr, DecidableEq

namespace History

def root : History := ⟨0,[]⟩

def push (u : History) (L : Language) (i : Nat) : History :=
  ⟨L.append u.current i, (u.current,i)::u.sent⟩

def build (L : Language) (u : List Nat) : History := u.foldl (fun h i => h.push L i) root

def Known (u : History) (x : Nat) : Prop :=
  x = u.current ∨ ∃ i, (x,i) ∈ u.sent

def Admits (u : History) (L : Language) (e i : Nat) : Prop := L.test e (L.append u.current i) = 1

/-- The letter test on each traversed edge. The root is always legal. -/
def Legal (L : Language) (e : Nat) (w : List Nat) : Prop :=
  ∀ p ∈ (build L w).sent, L.test e (L.append p.1 p.2) = 1

structure Good (u : History) (L : Language) (e : Nat) : Prop where
  root : u.Known 0
  steps : ∀ p ∈ u.sent, L.test e (L.append p.1 p.2) = 1 ∧ u.Known (L.append p.1 p.2)

def answer (x : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p::ps => if x = p.1 then p.2 else answer x ps

def reply (u : History) (x : Nat) : Nat := answer x u.sent

variable {u : History} {L : Language} {e x i : Nat} {w : List Nat}

theorem build_snoc (L : Language) (w : List Nat) (i : Nat) :
    build L (w ++ [i]) = (build L w).push L i := by
  rw [build, List.foldl_append]
  rfl

theorem legal_snoc : Legal L e (w ++ [i]) ↔ Legal L e w ∧ (build L w).Admits L e i := by
  unfold Legal Admits
  rw [build_snoc]
  simp only [push, List.forall_mem_cons, and_comm]

theorem root_good (L : Language) (e : Nat) : root.Good L e :=
  ⟨Or.inl rfl, fun _ hp => False.elim (List.not_mem_nil hp)⟩

theorem Known.enter (h : u.Known x) (L : Language) (i : Nat) :
    ∃ j, (x,j) ∈ (u.push L i).sent := by
  rcases h with rfl|⟨j,hj⟩
  · exact ⟨i, List.mem_cons_self⟩
  exact ⟨j, List.mem_cons_of_mem _ hj⟩

theorem Known.push (h : u.Known x) (L : Language) (i : Nat) :
    (u.push L i).Known x := Or.inr (h.enter L i)

theorem Good.push (g : u.Good L e) (a : u.Admits L e i) : (u.push L i).Good L e := by
  refine ⟨g.root.push _ _, ?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|mem
  · exact ⟨a, Or.inl rfl⟩
  exact ⟨(g.steps p mem).1, (g.steps p mem).2.push _ _⟩

theorem answer_mem {ps : List (Nat × Nat)} (m : ∃ j, (x,j) ∈ ps) :
    (x,answer x ps) ∈ ps := by
  induction ps with
  | nil =>
    obtain ⟨_,h⟩ := m
    exact (List.not_mem_nil h).elim
  | cons p ps ih =>
    rw [answer]
    split
    · next h => rw [h]; exact List.mem_cons_self
    next h =>
      obtain ⟨j,hj⟩ := m
      apply List.mem_cons_of_mem
      apply ih
      refine ⟨j, (List.mem_cons.mp hj).resolve_left ?_⟩
      exact fun bad => h (congrArg Prod.fst bad)

theorem Good.reply_ok (g : u.Good L e) (a : u.Admits L e i) (h : u.Known x) :
    let v := u.push L i
    L.test e (L.append x (v.reply x)) = 1 ∧ v.Known (L.append x (v.reply x)) :=
  (g.push a).steps _ (answer_mem (h.enter L i))

end History

end FiniteCopy
