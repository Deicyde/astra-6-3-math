import FrameSpine

namespace Frame
open Places Piece Panel

/-! A place reaching a following term is occupied by the first
vertex of a frame. The roots of the other terms still contribute
all their color-zero edges. -/

def Spine.feed (P : Spine (Piece h)) (K : Nat → Nat → Prop) (j x : Nat) :=
  (j = 0 ∧ P.roots x) ∨ ∃ i, i < P.count ∧ x = P.mark i ∧ K j i

def Spine.port (P : Spine (Piece h)) (a : Nat) (Z : Piece h) : Ink :=
  fun j x y => P.feed (fun k i => Z.pin k (a+i) y) j x

variable {h a i j k x y : Nat} {X Y Z : Piece h} {Q : Chunk (Piece h)}
  {P : Spine (Piece h)} {r : Route}

theorem Spine.feed_last (Q : Chunk (Piece h)) (K : Nat → Nat → Prop) (j x : Nat) :
    (last Q).feed K j x ↔ j = 0 ∧ Q.roots x ∨ x = 0 ∧ K j 0 := by
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨i,l,m,n⟩
    rw [count] at l
    obtain rfl : i = 0 := by omega
    exact ⟨m,n⟩
  rintro ⟨m,n⟩;exact ⟨0,Nat.zero_lt_succ _,m,n⟩

theorem Spine.feed_head (Q : Chunk (Piece h)) (P : Spine (Piece h)) (K : Nat → Nat → Prop)
    (j x : Nat) : (head Q P).feed K j x ↔
    if x < Q.close.body.size then j = 0 ∧ Q.roots x ∨ x = 0 ∧ K j 0
    else P.feed (fun k i => K k (i+1)) j (x-Q.close.body.size) := by
  have n := Q.close.pos
  rw [feed,roots,count]
  split
  · apply or_congr Iff.rfl
    constructor
    · rintro ⟨i,l,m,n⟩
      cases i with
      | zero => exact ⟨m,n⟩
      | succ i => rw [mark] at m;omega
    rintro ⟨m,l⟩
    exact ⟨0,by omega,m,l⟩
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨i,l,m,n⟩
    cases i with
    | zero => rw [mark_zero] at m;omega
    | succ i =>
      rw [mark] at m
      exact ⟨i,by omega,by omega,n⟩
  rintro ⟨i,l,m,u⟩
  exact ⟨i+1,by omega,by rw [mark];omega,u⟩

namespace Bank

theorem n (b : Bank a P) : P.close.n = a := b.close
theorem fill_n (b : Bank a P) (Z : Piece h) : (P.fill Z).n = a := b.fill Z

theorem seam (b : Bank a P) (l : Z.n = a+P.count) :
    Seam P.close (P.fill Z) Z (P.port a Z) := by
  induction b with
  | @last a Q t =>
    rw [Spine.count] at l
    apply (t.shell (Z:=Z) (by omega)).change
    funext j x y
    rw [Piece.port,Spine.port,Spine.feed_last,t.n,Nat.add_zero]
  | @head a Q P t b ih =>
    rw [Spine.count] at l
    have e := ih (by omega)
    have u := t.shell (Z:=P.close) (by rw [b.n];omega)
    have v := t.shell (Z:=P.fill Z) (by rw [b.fill_n];omega)
    have h := e.bind u v (.inl (by rw [t.n,b.n];omega))
    apply h.change
    funext j x y
    rw [connect,Piece.port,Spine.port,Spine.port,Spine.feed_head,t.n,Nat.add_zero]
    simp only [Nat.add_zero,Nat.add_right_comm _ 1,Nat.add_assoc]

theorem size (t : Rises a a Q) (b : Bank (a+1) P) :
    (Spine.head Q P).close.body.size = Q.close.body.size+P.close.body.size :=
  (t.shell (Z:=P.close) (Nat.le_of_eq b.n)).size

theorem mark_lt (b : Bank a P) (v : i < P.count) : P.mark i < P.close.body.size := by
  induction b generalizing i with
  | @last a Q t => exact Q.close.pos
  | @head a Q P t b ih =>
    rw [Spine.count] at v
    rw [size t b]
    cases i with
    | zero => rw [Spine.mark_zero];have := Q.close.pos;omega
    | succ i => rw [Spine.mark];exact Nat.add_lt_add_left (ih (by omega)) _

theorem mark_strict (b : Bank a P) (u : i < k) (v : k < P.count) : P.mark i < P.mark k := by
  induction b generalizing i k with
  | last t => rw [Spine.count] at v;omega
  | @head a Q P t b ih =>
    rw [Spine.count] at v
    cases k with
    | zero => omega
    | succ k =>
      rw [Spine.mark]
      cases i with
      | zero => rw [Spine.mark_zero];have := Q.close.pos;omega
      | succ i =>
        rw [Spine.mark];exact Nat.add_lt_add_left (ih (by omega) (by omega)) _

theorem body_move (b : Bank a P) (u : Fits a r) : (P.move r).close.body = P.close.body := by
  rw [←b.run_close u,run_body]

theorem mark_move (b : Bank a P) (u : Fits a r) : (P.move r).mark = P.mark := by
  induction b with
  | last t => rfl
  | head t _ ih =>
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      rw [Spine.move,Spine.mark,Spine.mark,←t.run_close u,run_body,ih (u.mono (by omega))]

theorem roots_move (b : Bank a P) (u : Fits a r) : (P.move r).roots = P.roots := by
  induction b with
  | last t => exact Chunk.roots_move _ _
  | head t _ ih =>
    funext x
    rw [Spine.move,Spine.roots,Spine.roots,Chunk.roots_move,
      ←t.run_close u,run_body,ih (u.mono (by omega))]

theorem feed_move (b : Bank a P) (u : Fits a r) (K : Nat → Nat → Prop) :
    (P.move r).feed K = P.feed K := by
  funext j x
  rw [Spine.feed,Spine.feed,Spine.count_move,b.roots_move u,b.mark_move u]

end Bank
end Frame
