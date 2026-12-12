import FrameSeam
import FrameRibbon

/-! Distinguished vertices of a chain of frames and the skipped
roots between them. Arity stays strictly above the starting arity
until the next frame. -/
namespace Frame
open Panel Places Piece

def Chunk.roots : Chunk (Piece h) → Nat → Prop
  | one _, x => x = 0
  | more X Q, x => if x < X.body.size then x = 0 else Q.roots (x-X.body.size)

variable {h a b i x : Nat} {X Y Z : Piece h} {Q : Chunk (Piece h)} {r : Route}

theorem run_body (r : Route) (X : Piece h) : (run r X).body = X.body := by
  induction r generalizing X with
  | nil => rfl
  | cons p r ih =>
    rw [run,ih]
    exact Piece.plant_body p X

theorem Chunk.roots_move (Q : Chunk (Piece h)) (r : Route) :
    (Q.move r).roots = Q.roots := by
  induction Q with
  | one => rfl
  | more X Q ih =>
    funext x;rw [move,roots,roots,ih,run_body]

theorem Rises.n (t : Rises a b Q) : Q.close.n = b := t.close

theorem Rises.shell (t : Rises a b Q) (m : Z.n ≤ a+1) :
    Shell Q.close (Q.fill Z) Z Q.roots := by
  induction t with
  | one => exact shell_pair _ _
  | @more c X Q lo gt gap tail ih =>
    have v := tail.n
    have u := ih.bind (shell_pair X Q.close) (shell_pair X (Q.fill Z)) (.inr (by omega))
    apply u.change
    funext j x y
    unfold connect port
    rw [Chunk.roots,Chunk.close]
    apply propext
    have c0 := X.pos
    have off : ¬Z.pin j Q.close.n y := no_pin (by omega)
    split
    · rfl
    · have ne : x ≠ 0 := by omega
      simp only [off,and_false,or_false,show (X ⋈ Q.close).n = X.n from rfl,ne,false_and]

inductive Spine (T : Type) where
  | last (Q : Chunk T)
  | head (Q : Chunk T) (P : Spine T)

namespace Spine
variable {T : Type} [Places T]

def count : Spine T → Nat
  | last _ => 1
  | head _ P => P.count+1

def start : Spine T → Chunk T
  | last Q | head Q _ => Q

def fill : Spine T → T → T
  | last Q, Z => Q.fill Z
  | head Q P, Z => Q.fill (P.fill Z)

def close : Spine T → T
  | last Q => Q.close
  | head Q P => Q.fill P.close

def move (r : Route) : Spine T → Spine T
  | last Q => last (Q.move r)
  | head Q P => head (Q.move r) (P.move r)

def mark : Spine (Piece h) → Nat → Nat
  | last _, _ => 0
  | head _ _, 0 => 0
  | head Q P, i+1 => Q.close.body.size + P.mark i

def roots : Spine (Piece h) → Nat → Prop
  | last Q, x => Q.roots x
  | head Q P, x => if x < Q.close.body.size then Q.roots x else P.roots (x-Q.close.body.size)

omit [Places T] in
theorem pos (P : Spine T) : 0 < P.count := by cases P <;> simp [count]

@[simp] theorem mark_zero (P : Spine (Piece h)) : P.mark 0 = 0 := by cases P <;> rfl

@[simp] theorem count_move (P : Spine T) (r : Route) : (P.move r).count = P.count := by
  induction P <;> simp_all [count,move]

@[simp] theorem move_nil (P : Spine T) : P.move [] = P := by
  induction P <;> simp_all [move]

theorem move_sum (P : Spine T) (r s : Route) : P.move (r++s) = (P.move r).move s := by
  induction P <;> simp_all [move,Chunk.move_sum]

end Spine

inductive Bank {T : Type} [Places T] : Nat → Spine T → Prop where
  | last {a : Nat} {Q : Chunk T} (g : Rises a a Q) : Bank a (.last Q)
  | head {a : Nat} {Q : Chunk T} {P : Spine T} (g : Rises a a Q) (t : Bank (a+1) P) :
      Bank a (.head Q P)

namespace Bank
variable {T : Type} [Places T] {P : Spine T} {U : T}

theorem start (b : Bank a P) : Rises a a P.start := by cases b <;> assumption

theorem close (b : Bank a P) : ar P.close = a := by
  cases b with
  | last g => exact g.close
  | head g => exact g.fill _

theorem fill (b : Bank a P) (U : T) : ar (P.fill U) = a := by
  cases b with
  | last g | head g => exact g.fill _

theorem move (b : Bank a P) (g : Fits a r) : Bank (a+r.length) (P.move r) := by
  induction b with
  | last t => exact .last (t.move g)
  | @head a Q P t _ ih =>
    apply Bank.head (t.move g)
    rw [Nat.add_right_comm]
    exact ih (g.mono (by omega))

theorem run_close (b : Bank a P) (g : Fits a r) :
    run r P.close = (P.move r).close := by
  induction b with
  | last t => exact t.run_close g
  | head t h ih =>
    rw [Spine.close,t.run_fill g h.close,ih (g.mono (by omega))]
    rfl

theorem run_fill (b : Bank a P) (g : Fits a r) (m : ar U = a+P.count) :
    run r (P.fill U) = (P.move r).fill (run r U) := by
  induction b with
  | last t => exact t.run_fill g m
  | head t h ih =>
    rw [Spine.fill,t.run_fill g (h.fill _),ih (g.mono (by omega))
      (by rw [Spine.count] at m;omega)]
    rfl

end Bank
end Frame
