import PivotBarrier

/-! A conservative change of numerical vocabulary. Five equations for
the search reduction and two equations for pairing are supplied by
an explicit interpretation. An ordinary binary symbol of the old
language is singled out as the Boolean to be searched. -/
namespace FiniteCopy
open Term Ranks

namespace Coordinates
def both (x y : Term) := app 7 x y
def fst (x : Term) := app 8 x (lit 0)
def snd (x : Term) := app 9 x (lit 0)
def fstAx := (fst (both (var 0) (var 1)),var 0)
def sndAx := (snd (both (var 0) (var 1)),var 1)
structure Laws (R : Arithmetic) : Prop where
  fst : R.ax 5 = fstAx
  snd : R.ax 6 = sndAx
end Coordinates

namespace Expand
open Search

def index (a i : Nat) :=
  if i < 3 then i else if i = a+5 then 6 else i+10

def term (a : Nat) : Term → Term
  | .lit n => .lit n
  | .var j => .var j
  | .app i x y => .app (index a i) (term a x) (term a y)

def record (n t : Nat) := pair n t + 1
def next (q i : Nat) :=
  if q = 0 then record i 0 else record (leftNum (q-1)) (rightNum (q-1)+1)

def test (L : Language) (a _ q : Nat) :=
  let t := rightNum (q-1)
  if t = 0 then 1 else L.aux a (leftNum (q-1)) (t-1)

def ops (L : Language) (a : Nat) : Nat → Nat → Nat → Nat
  | 0, n, t => record n t
  | 1, n, t => L.aux a n t
  | 2, n, t => pair n t
  | 3, n, _ => leftNum n
  | 4, n, _ => rightNum n
  | k+5, n, t => L.eval k n t

def language (L : Language) (a : Nat) : Language := ⟨next,test L a,ops L a⟩

def laws (R : Arithmetic) (a : Nat) : Nat → Term × Term
  | 0 => origin
  | 1 => advance
  | 2 => unitEq
  | 3 => inspect
  | 4 => launch
  | 5 => Coordinates.fstAx
  | 6 => Coordinates.sndAx
  | i+7 => (term a (R.ax i).1,term a (R.ax i).2)

theorem keep_eval (L : Language) (a i x y : Nat) :
    (language L a).eval (index a i) x y = L.eval i x y := by
  rw [index]
  split
  · next l =>
      match i with
      | 0 | 1 | 2 => rfl
      | i+3 => omega
  split
  · next e => rw [e];rfl
  rfl

theorem kept (L : Language) (a : Nat) (v : Nat → Nat) (t : Term) :
    (term a t).eval (language L a) v = t.eval L v := by
  induction t with
  | lit | var => rfl
  | app i x y ix iy => rw [term,eval,ix,iy,keep_eval,eval]

theorem law (R : Arithmetic) (a i : Nat) (v : Nat → Nat) :
    (laws R a i).1.eval (language R.lang a) v = (laws R a i).2.eval (language R.lang a) v := by
  match i with
  | 0 => rfl
  | 1 =>
    change next (record (v 0) (v 1)) (v 2) = record (v 0) (v 1+1)
    simp [next,record]
  | 2 => rfl
  | 3 =>
    change test R.lang a 0 (record (v 0) (v 1+1)) = R.lang.aux a (v 0) (v 1)
    simp [test,record]
  | 4 =>
    change test R.lang a 0 (record (v 0) 0) = 1
    simp [test,record]
  | 5 => exact left_pair _ _
  | 6 => exact right_pair _ _
  | i+7 =>
    change (term a (R.ax i).1).eval (language R.lang a) v =
      (term a (R.ax i).2).eval (language R.lang a) v
    rw [kept,kept,R.law]

def system (R : Arithmetic) (a : Nat) : Arithmetic :=
  ⟨language R.lang a,laws R a,law R a⟩

theorem equations (R : Arithmetic) (a : Nat) : Equations (system R a) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem projections (R : Arithmetic) (a : Nat) : Coordinates.Laws (system R a) :=
  ⟨rfl,rfl⟩

theorem live_def (R : Arithmetic) (a n t : Nat) : live (system R a) n t = R.lang.aux a n t := rfl

end Expand
end FiniteCopy
