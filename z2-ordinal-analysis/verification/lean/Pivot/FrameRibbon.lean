import FrameTests

/-! A nonempty list of right-associated grafts. Appending at the final
term is distinct from grafting onto the root of the closed list. -/
namespace Frame
open Places

inductive Chunk (T : Type) where
  | one (X : T)
  | more (X : T) (q : Chunk T)

variable {T : Type} [Places T]

namespace Chunk

def first : Chunk T → T
  | one X | more X _ => X

def close : Chunk T → T
  | one X => X
  | more X q => X ⋈ q.close

def fill : Chunk T → T → T
  | one X, Y => X ⋈ Y
  | more X q, Y => X ⋈ q.fill Y

def move (r : Route) : Chunk T → Chunk T
  | one X => one (run r X)
  | more X q => more (run r X) (q.move r)

def adj (p : Slot) : Chunk T → Chunk T
  | one X => one (ins p X)
  | more X q => more (ins p X) (if p.pos < ar q.first then q.adj p else q)

variable (Q : Chunk T) (Y : T) (r s : Route) (p : Slot)

theorem ar_close : ar Q.close = ar Q.first := by cases Q <;> simp [first,close,ar_graft]

theorem ar_fill : ar (Q.fill Y) = ar Q.first := by cases Q <;> simp [first,fill,ar_graft]

theorem first_move : (Q.move r).first = run r Q.first := by cases Q <;> rfl

theorem first_adj : (Q.adj p).first = ins p Q.first := by cases Q <;> rfl

@[simp] theorem move_nil : Q.move [] = Q := by induction Q <;> simp_all [move]

theorem move_sum : Q.move (r++s) = (Q.move r).move s := by
  induction Q <;> simp_all [move,run_sum]

end Chunk

inductive Rises (a : Nat) : Nat → Chunk T → Prop where
  | one {X : T} (lo : a ≤ ar X) : Rises a (ar X) (.one X)
  | more {b : Nat} {X : T} {Q : Chunk T} (lo : a ≤ ar X)
      (gt : a < b) (byOne : b ≤ ar X+1) (tail : Rises a b Q) :
      Rises a (ar X) (.more X Q)

variable {a b c : Nat} {X Y : T} {Q : Chunk T} {r s : Route} {i p : Slot}

namespace Rises

theorem first (h : Rises a b Q) : ar Q.first = b := by cases h <;> rfl

theorem lo (h : Rises a b Q) : a ≤ b := by cases h <;> assumption

theorem close (h : Rises a b Q) : ar Q.close = b := by rw [Chunk.ar_close,h.first]

theorem fill (h : Rises a b Q) (Y : T) : ar (Q.fill Y) = b := by rw [Chunk.ar_fill,h.first]

theorem adj (h : Rises a b Q) (_l : a < p.pos) (m : p.pos ≤ b) :
    Rises a (b+1) (Q.adj p) := by
  induction h with
  | @one X lo =>
    rw [Chunk.adj,←ar_ins _ _ m]
    exact .one (by rw [ar_ins _ _ m];omega)
  | @more c X R lo g k t ih =>
    have eq := ar_ins p X m
    rw [Chunk.adj,t.first,←eq]
    split
    · exact .more (by omega) (by omega) (by omega) (ih (by omega))
    exact .more (by omega) g (by omega) t

theorem adj_close (h : Rises a b Q) (m : p.pos ≤ b) :
    (Q.adj p).close = ins p Q.close := by
  induction h with
  | one => rfl
  | @more c X R lo g k t ih =>
    have z := t.close
    rw [Chunk.adj,t.first,Chunk.close,Chunk.close]
    split
    · rw [hit _ _ _ m (by omega) (by omega),ih (by omega)]
    rw [miss _ _ _ m (by omega)]

theorem adj_fill (h : Rises a b Q) (l : ar Y ≤ p.pos) (m : p.pos ≤ b) :
    (Q.adj p).fill Y = ins p (Q.fill Y) := by
  induction h with
  | one => exact (miss _ _ _ m l).symm
  | @more c X R lo g k t ih =>
    have z := t.fill Y
    rw [Chunk.adj,t.first,Chunk.fill,Chunk.fill]
    split
    · rw [hit _ _ _ m (by omega) (by omega),ih (by omega)]
    rw [miss _ _ _ m (by omega)]

theorem lift (h : Rises a b Q) (m : p.pos ≤ a) :
    Rises (a+1) (b+1) (Q.move [p]) := by
  induction h with
  | @one X lo =>
    have z := ar_ins p X (by omega)
    change Rises _ _ (.one (ins p X))
    rw [←z];exact .one (by omega)
  | @more c X R lo g k t ih =>
    have z := ar_ins p X (by omega)
    change Rises _ _ (.more (ins p X) _)
    rw [←z];exact .more (by omega) (by omega) (by omega) ih

theorem move (h : Rises a b Q) (m : Fits a r) :
    Rises (a+r.length) (b+r.length) (Q.move r) := by
  induction r generalizing a b Q with
  | nil => simpa using h
  | cons p r ih =>
    rw [Fits] at m
    have f := ih (h.lift m.1) m.2
    rw [←Chunk.move_sum,List.singleton_append] at f
    rw [List.length_cons]
    simpa only [Nat.add_right_comm _ 1,Nat.add_assoc] using f

theorem run_close (h : Rises a b Q) (m : Fits a r) :
    run r Q.close = (Q.move r).close := by
  induction h with
  | one => rfl
  | @more c X R lo g k t ih =>
    rw [Chunk.close,m.graft lo (by rw [t.close];exact k) (by rw [t.close];exact g),ih]
    rfl

theorem run_fill (h : Rises a b Q) (m : Fits a r) (l : ar Y = a+1) :
    run r (Q.fill Y) = (Q.move r).fill (run r Y) := by
  induction h with
  | one lo => exact m.graft lo (by omega) (by omega)
  | @more c X R lo g k t ih =>
    rw [Chunk.fill,m.graft lo (by rw [t.fill];exact k) (by rw [t.fill];exact g),ih]
    rfl

theorem adj_lift (h : Rises a b Q) (low : i.pos ≤ a) (l : a < p.pos) (m : p.pos ≤ b) :
    (Q.adj p).move [i] = (Q.move [i]).adj (p.raise 1) := by
  induction h with
  | one => exact congrArg Chunk.one (switch _ _ _ (by omega) m)
  | @more c X R lo g k t ih =>
    have e := (t.lift low).first
    rw [Chunk.adj,Chunk.move,Chunk.move,Chunk.adj,t.first,e,Slot.up]
    congr 1
    · exact switch _ _ _ (by omega) m
    by_cases j : p.pos < c
    · rw [if_pos j,if_pos (by omega),ih (by omega)]
    rw [if_neg j,if_neg (by omega)]

theorem adj_move (h : Rises a b Q) (low : Fits a r) (l : a < p.pos) (m : p.pos ≤ b) :
    (Q.adj p).move r = (Q.move r).adj (p.raise r.length) := by
  induction r generalizing a b Q p with
  | nil => simp
  | cons i r ih =>
    rw [Fits] at low
    have q := ih (p:=p.raise 1) (h.lift low.1) low.2
      (Nat.succ_lt_succ l) (Nat.succ_le_succ m)
    rw [←Chunk.move_sum,List.singleton_append,Slot.raise_twice,Nat.add_comm 1] at q
    rw [show i::r=[i]++r from rfl,Chunk.move_sum,h.adj_lift low.1 l m]
    exact q

end Rises
end Frame
