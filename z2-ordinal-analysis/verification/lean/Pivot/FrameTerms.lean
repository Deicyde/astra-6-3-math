import Init

/-! The place calculus for finite rows. Here colour 0 is a physical
colour. A place supplies incidences in strictly positive colours. -/
namespace Frame

structure Slot where
  pos : Nat
  mask : Nat
  deriving Repr, DecidableEq

def Slot.raise (p : Slot) (i : Nat) : Slot := ⟨p.pos+i,p.mask⟩

@[simp] theorem Slot.up (p : Slot) (i : Nat) : (p.raise i).pos = p.pos+i := rfl

@[simp] theorem Slot.raise_zero (p : Slot) : p.raise 0 = p := rfl

theorem Slot.raise_twice (p : Slot) (i j : Nat) :
    (p.raise i).raise j = p.raise (i+j) := by
  simp only [raise,Nat.add_assoc]

class Places (T : Type) where
  ar : T → Nat
  graft : T → T → T
  ins : Slot → T → T
  ar_graft : ∀ X Y, ar (graft X Y) = ar X
  ar_ins : ∀ p X, p.pos ≤ ar X → ar (ins p X) = ar X + 1
  switch : ∀ i p X, i.pos < p.pos → p.pos ≤ ar X →
    ins i (ins p X) = ins (p.raise 1) (ins i X)
  hit : ∀ p X Y, p.pos ≤ ar X → ar Y ≤ ar X + 1 → p.pos < ar Y →
    ins p (graft X Y) = graft (ins p X) (ins p Y)
  miss : ∀ p X Y, p.pos ≤ ar X → ar Y ≤ p.pos →
    ins p (graft X Y) = graft (ins p X) Y

open Places

scoped infixr:67 " ⋈ " => Places.graft

abbrev Route := List Slot

def shift (r : Route) (n : Nat) : Route := r.map (fun s => s.raise n)

@[simp] theorem shift_zero (r : Route) : shift r 0 = r := by
  simp [shift]

theorem shift_twice (r : Route) (m n : Nat) : shift (shift r m) n = shift r (m+n) := by
  simp [shift,List.map_map,Function.comp_def,Slot.raise_twice]

theorem shift_sum (r s : Route) (n : Nat) :
    shift (r ++ s) n = shift r n ++ shift s n := List.map_append

@[simp] theorem shift_len (r : Route) (n : Nat) : (shift r n).length = r.length := List.length_map _

def run {T : Type} [Places T] : Route → T → T
  | [], X => X
  | s::r, X => run r (ins s X)

def Fits : Nat → Route → Prop
  | _, [] => True
  | a, s::r => s.pos ≤ a ∧ Fits (a+1) r

def Late : Nat → Nat → Route → Prop
  | _, _, [] => True
  | a, b, s::r => a < s.pos ∧ s.pos ≤ b ∧ Late a (b+1) r

variable {T : Type} [Places T] {X Y : T} {r l : Route} {p : Slot} {a b c : Nat}

@[simp] theorem run_nil (X : T) : run [] X = X := rfl

theorem run_sum (r l : Route) (X : T) : run (r++l) X = run l (run r X) := by
  induction r generalizing X with
  | nil => rfl
  | cons s r ih => exact ih _

theorem Fits.mono (q : Fits a r) (l : a ≤ b) : Fits b r := by
  induction r generalizing a b with
  | nil => trivial
  | cons s r ih =>
    rw [Fits] at q ⊢
    exact ⟨Nat.le_trans q.1 l,ih q.2 (Nat.succ_le_succ l)⟩

theorem Fits.ar_run (q : Fits a r) (l : a ≤ ar X) : ar (run r X) = ar X + r.length := by
  induction r generalizing a X with
  | nil => rfl
  | cons s r ih =>
    rw [Fits] at q
    have e := ar_ins s X (Nat.le_trans q.1 l)
    rw [run,ih q.2 (by omega),e,List.length_cons]
    omega

theorem Fits.graft (q : Fits a r) (m : a ≤ ar X)
    (l : ar Y ≤ ar X+1) (h : a < ar Y) :
    run r (X ⋈ Y) = run r X ⋈ run r Y := by
  induction r generalizing a X Y with
  | nil => rfl
  | cons s r ih =>
    rw [Fits] at q
    have b := q.1
    rw [run,hit _ _ _ (by omega) l (by omega),run,run]
    have x := ar_ins s X (by omega)
    have y := ar_ins s Y (by omega)
    exact ih q.2 (by omega) (by omega) (by omega)

theorem Late.fits (q : Late a b r) : Fits b r := by
  induction r generalizing b with
  | nil => trivial
  | cons s r ih =>
    rw [Late] at q
    exact ⟨q.2.1,ih q.2.2⟩

theorem Late.sum (q : Late a b r) (f : Late a (b+r.length) l) : Late a b (r++l) := by
  induction r generalizing b with
  | nil => exact f
  | cons s r ih =>
    rw [Late] at q
    rw [List.cons_append,Late]
    exact ⟨q.1,q.2.1,ih q.2.2 (by rw [List.length_cons] at f;rw [show b+1+r.length = b+(r.length+1) by omega];exact f)⟩

theorem Late.raised (q : Late a b r) (i : Nat) : Late (a+i) (b+i) (shift r i) := by
  induction r generalizing b with
  | nil => trivial
  | cons s r ih =>
    rw [Late] at q
    change _ < (s.raise i).pos ∧ (s.raise i).pos ≤ _ ∧ Late _ _ (shift r i)
    rw [Slot.up,show b+i+1=b+1+i by omega]
    exact ⟨Nat.add_lt_add_right q.1 _, Nat.add_le_add_right q.2.1 _, ih q.2.2⟩

theorem Late.commute (q : Late a b r) (h : p.pos ≤ a) (e : b ≤ ar X) :
    ins p (run r X) = run (shift r 1) (ins p X) := by
  induction r generalizing X b with
  | nil => rfl
  | cons s r ih =>
    rw [Late] at q
    have f := q.1
    have g := Nat.le_trans q.2.1 e
    rw [run,ih q.2.2 (by rw [ar_ins _ _ g];omega),switch _ _ _ (by omega) g]
    rfl

end Frame
