import FrameCascade

/-! Equality of the two proposed families of children with the
literal graph expansion. No model assumptions enter this calculation. -/
namespace Frame
open Places Piece Panel

def Masks.matching (J : Masks) (n a s : Nat) (Z : Piece h) :=
  ∀ i, i < n → ∀ j, 0 < j → j < h+2 →
    (enabled (J i) j ↔ j < s ∧ Z.pin j (a+i) 0)

def Chunk.stack (Q : Chunk (Piece h)) : Nat → Piece h
  | 0 => Q.close
  | n+1 => Q.fill (Q.stack n)

variable {h a s j i x y : Nat} {X Y Z : Piece h} {P : Spine (Piece h)} {J : Masks}
  {Q : Chunk (Piece h)}

theorem Piece.cone (X : Piece h) (l : y < X.body.size) :
    y = 0 ∨ X.body.E 0 0 y := by
  by_cases p : y = 0
  · exact .inl p
  exact .inr (X.root (by omega) l)

theorem Bank.high_image (b : Bank a P) (n : Z.n = a+P.count)
    (m : Z.body.size = 1) (l : 0 < s) (r : J.matching P.count a s Z) (q : Nat) :
    (P.fill Z).Echo (Spine.spiral J q a P) 0 P.close.body.size s q := by
  apply (b.spiral J q).echo (b.seam n) m
  intro j x y h0 _ yb
  rw [Spine.crossing,Spine.port,Spine.feed,Spine.feed]
  by_cases k : j = 0
  · subst j
    have off : ∀ i, ¬Z.pin 0 (a+i) 0 := fun i e => by have := Z.dom e;omega
    simp [enabled,l,off,P.close.cone yb]
  have j1 : 0 < j := by omega
  simp only [k,false_and,false_or]
  constructor
  · rintro ⟨i,w,z,g,o⟩
    obtain ⟨lt,pin⟩ := (r i w j j1 h0).mp g
    exact ⟨lt,⟨i,w,z,pin⟩,o⟩
  rintro ⟨lt,⟨i,w,z,pin⟩,o⟩
  exact ⟨i,w,z,(r i w j j1 h0).mpr ⟨lt,pin⟩,o⟩

theorem Rises.series (b : Rises a a Q) (q : Nat) :
    Series Q.close (Q.stack q) (fun j x _ => j = 0 ∧ Q.roots x) q := by
  induction q with
  | zero => exact series_zero _ _
  | succ q ih =>
    have k := ih.n.trans b.n
    rw [Chunk.stack]
    apply ih.prepend (b.shell (by omega)) rfl (by intros;rfl)
    intro j x i y _ _ _ _
    rw [port,b.n]
    simp only [no_pin (X:=Q.stack q) (i:=a) (by omega),and_false,or_false]

theorem Rises.low_image (b : Rises a a Q) (n : Z.n = a+1)
    (m : Z.body.size = 1) (q : Nat) :
    (Q.fill Z).Echo (Q.stack q) 0 Q.close.body.size 1 q := by
  apply (b.series q).echo (b.shell (Nat.le_of_eq n)) m
  intro j x y _ _ yb
  rw [port]
  constructor
  · rintro ⟨rfl,u⟩
    exact ⟨by decide,.inl ⟨rfl,u⟩,Q.close.cone yb⟩
  rintro ⟨z,b,_⟩
  rcases b with b|⟨_,b⟩
  · exact b
  have := Z.dom b;omega

theorem Rises.liftEcho {z : Nat} (b : Rises a z Q) {p d s q : Nat} (e : X.Echo Y p d s q) :
    (Q.fill X).Echo (Q.fill Y) (Q.close.body.size+p) d s q := by
  induction b with
  | one => exact e.left _
  | @more c U R lo m k b ih =>
    have u := ih.left U
    rw [Chunk.fill,Chunk.fill,Chunk.close]
    change (U.pair _).Echo (U.pair _) ((U.pair _).body.size+p) _ _ _
    rw [pair_size,Nat.add_assoc]
    exact u

end Frame
