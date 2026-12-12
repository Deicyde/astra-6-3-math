import FrameTerms

/-! A test is a finite composition of prefix and insertion operations.
Ports a b c t means that t takes arity b to c above a base of depth a.
Once the base has been reached no further operation is allowed. -/
namespace Frame
open Places

inductive Test (T : Type) where
  | pass
  | add (X : T)
  | extra (p : Slot)
  | chain (t u : Test T)

variable {T : Type} [Places T]

infixr:60 " ▷ " => Test.chain

def Test.use : Test T → T → T
  | pass, X => X
  | add Y, X => Y ⋈ X
  | extra p, X => ins p X
  | chain t u, X => u.use (t.use X)

def Test.carry (r : Route) : Test T → Test T
  | pass => pass
  | add Y => add (run r Y)
  | extra p => extra (p.raise r.length)
  | chain t u => chain (t.carry r) (u.carry r)

def Test.slots : Route → Test T
  | [] => pass
  | s::r => extra s ▷ slots r

inductive Ports (a : Nat) : Nat → Nat → Test T → Prop where
  | pass {b} (lo : a ≤ b) : Ports a b b .pass
  | add {b X} (lo : a < b) (high : a ≤ ar X) (gap : b ≤ ar X + 1) :
      Ports a b (ar X) (.add X)
  | extra {b p} (lo : a < p.pos) (high : p.pos ≤ b) :
      Ports a b (b+1) (.extra p)
  | chain {b c d t u} : Ports a b c t → Ports a c d u → Ports a b d (t ▷ u)

variable {a b c d : Nat} {t u : Test T} {X Y : T} {r s : Route} {p : Slot}

theorem Test.slots_use (r : Route) (X : T) : (slots r).use X = run r X := by
  induction r generalizing X with
  | nil => rfl
  | cons p r ih => exact ih _

theorem Test.slots_carry (r s : Route) :
    (slots r : Test T).carry s = slots (shift r s.length) := by
  induction r with
  | nil => rfl
  | cons p r ih => rw [slots,carry,ih];rfl

@[simp] theorem Test.carry_nil (t : Test T) : t.carry [] = t := by
  induction t <;> simp_all only [carry,run_nil,List.length_nil,Slot.raise_zero]

theorem Test.carry_sum (t : Test T) (r s : Route) :
    (t.carry r).carry s = t.carry (r ++ s) := by
  induction t <;> simp_all only [carry,run_sum,Slot.raise_twice,List.length_append]

theorem Ports.input (f : Ports a b c t) : a ≤ b := by
  induction f with
  | pass => assumption
  | add | extra => omega
  | chain _ _ ih _ => exact ih

theorem Ports.output (f : Ports a b c t) : a ≤ c := by
  induction f with
  | pass | add => assumption
  | extra => omega
  | chain _ _ _ ih => exact ih

theorem Ports.loosen (f : Ports a b c t) (l : d ≤ a) : Ports d b c t := by
  induction f with
  | pass => exact .pass (by omega)
  | add _ _ g => exact .add (by omega) (by omega) g
  | extra _ g => exact .extra (by omega) g
  | chain _ _ ih jh => exact ih.chain jh

theorem Ports.slots (q : Late a b r) (l : a ≤ b) : Ports a b (b+r.length) (Test.slots r : Test T) := by
  induction r generalizing b with
  | nil => exact .pass l
  | cons p r ih =>
    rw [Late] at q
    rw [List.length_cons,show b+(r.length+1) = b+1+r.length by omega]
    exact (.extra q.1 q.2.1 : Ports a b (b+1) (.extra p : Test T)).chain (ih q.2.2 (by omega))

theorem Ports.arity (f : Ports a b c t) (m : ar X = b) : ar (t.use X) = c := by
  induction f generalizing X with
  | pass => exact m
  | add => exact ar_graft _ _
  | extra _ g => rw [Test.use,ar_ins _ _ (by omega),m]
  | chain _ _ ih jh => exact jh (ih m)

theorem Ports.lift (f : Ports a b c t) (h : p.pos ≤ a) :
    Ports (a+1) (b+1) (c+1) (t.carry [p]) := by
  induction f with
  | pass l => exact .pass (Nat.succ_le_succ l)
  | @add b X l x g =>
    change Ports _ _ _ (.add (ins p X))
    have e := ar_ins p X (by omega)
    rw [←e]
    exact .add (by omega) (by omega) (by omega)
  | extra l g => exact .extra (Nat.succ_lt_succ l) (Nat.succ_le_succ g)
  | chain _ _ ih jh => exact ih.chain jh

theorem Ports.commute (f : Ports a b c t) (h : p.pos ≤ a) (m : ar X = b) :
    ins p (t.use X) = (t.carry [p]).use (ins p X) := by
  induction f generalizing X with
  | pass => rfl
  | add => exact hit _ _ _ (by omega) (by omega) (by omega)
  | extra => exact switch _ _ _ (by omega) (by omega)
  | chain u _ ih jh => rw [Test.use,jh (u.arity m),ih m];rfl

theorem Ports.carry (f : Ports a b c t) (h : Fits a r) :
    Ports (a+r.length) (b+r.length) (c+r.length) (t.carry r) := by
  induction r generalizing a b c t with
  | nil => simpa using f
  | cons p r ih =>
    rw [Fits] at h
    have q := ih (f.lift h.1) h.2
    rw [Test.carry_sum,List.singleton_append] at q
    rw [List.length_cons]
    simpa only [Nat.add_right_comm _ 1, Nat.add_assoc] using q

theorem Ports.transport (f : Ports a b c t) (h : Fits a r) (m : ar X = b) :
    run r (t.use X) = (t.carry r).use (run r X) := by
  induction r generalizing a b c t X with
  | nil => rw [Test.carry_nil];rfl
  | cons p r ih =>
    rw [Fits] at h
    have q := f.input
    rw [run,f.commute h.1 m,ih (f.lift h.1) h.2 (by rw [ar_ins _ _ (by omega),m]),
      Test.carry_sum,List.singleton_append]
    rfl

end Frame
