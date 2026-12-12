import FramePlant

/-! Concrete verification of propagation, including the case where
an insertion is exactly at the end of the first factor's places. -/
namespace Frame
namespace Piece

variable {h j i x y : Nat} {X Y Z : Piece h} {p : Slot} {B : Panel h}

theorem source_left (Y : Piece h) (m : y < X.body.size) :
    (X.pair Y).source j i y ↔ X.source j i y := by
  rw [source,pair_n,pair_body,Panel.left _ _ m,pair_left _ m,source]

theorem source_right (l : 0 < j) (m : j < h+2) (g : i ≤ X.n) (d : y < Y.body.size) :
    (X.pair Y).source j i (X.body.size+y) ↔ Y.pin j i y := by
  rw [source,pair_n]
  rcases Nat.eq_or_lt_of_le g with rfl|b
  · rw [if_pos rfl,pair_body,Panel.across _ m X.pos d,link]
    simp [Nat.ne_of_gt X.pos,Nat.ne_of_gt l]
  rw [if_neg (by omega),pair_right _ b]

theorem plant_pair (a : p.pos ≤ X.n) (z : Z.body = Y.body)
    (endPin : ∀ j y, Z.pin j (X.n+1) y ↔ Y.pin j X.n y)
    (before : ∀ j i y, i < p.pos → (Z.pin j i y ↔ Y.pin j i y))
    (atPin : ∀ j y, 0 < j → j < h+2 → y < Y.body.size →
        (Z.pin j p.pos y ↔ enabled p.mask j ∧ Y.pin j p.pos y))
    (after : ∀ j i y, p.pos ≤ i → (Z.pin j (i+1) y ↔ Y.pin j i y)) :
    plant p (X.pair Y) = (plant p X).pair Z := by
  have b : p.pos ≤ (X.pair Y).n := a
  have eq : link (X.n+1) Z.pin = link X.n Y.pin := by
    funext j x y;unfold link;rw [endPin]
  refine ext (by rw [plant_body,pair_body,pair_body,plant_body,z,plant_n a,eq])
    (by rw [plant_n b,pair_n,pair_n,plant_n a]) ?_
  intro j i y l m k d
  rw [plant_n b,pair_n] at k
  rw [plant_body,pair_size] at d
  have k' : i < (plant p X).n := by rw [plant_n a];exact k
  rcases Panel.split y X.body.size with u|⟨y,rfl⟩
  · rw [pair_left Z (by rw [plant_body];exact u)]
    rcases Nat.lt_trichotomy i p.pos with e|rfl|e
    · rw [plant_before a e,plant_before b e,pair_left _ u]
    · rw [plant_at a l m u,plant_at b l m d,source_left _ u]
    cases i with
    | zero => omega
    | succ i => rw [plant_after a (by omega),plant_after b (by omega),pair_left _ u]
  have right : ((plant p X).pair Z).pin j i (X.body.size+y) ↔ Z.pin j i y := by
    simpa only [plant_body] using pair_right (j:=j) (y:=y) Z k'
  rw [right]
  rcases Nat.lt_trichotomy i p.pos with e|rfl|e
  · rw [plant_before b e,pair_right _ (by omega),before j _ y e]
  · rw [plant_at b l m d,source_right l m a (by omega),atPin j y l m (by omega)]
  cases i with
  | zero => omega
  | succ i =>
    rw [plant_after b (by omega),pair_right _ (by omega),after j _ y (by omega)]

theorem plant_hit (a : p.pos ≤ X.n) (_c : Y.n ≤ X.n+1) (b : p.pos < Y.n) :
    plant p (X.pair Y) = (plant p X).pair (plant p Y) := by
  have k := Nat.le_of_lt b
  apply plant_pair a (plant_body _ _) (fun _ _ => plant_after k a)
    (fun _ _ _ m => plant_before k m) _ (fun _ _ _ m => plant_after k m)
  intro j y l m d
  rw [plant_at k l m d,source,if_neg (by omega)]

theorem no_pin (a : X.n ≤ i) : ¬X.pin j i y := fun e => by
  have := (X.dom e).2.2.1;omega

theorem plant_miss (a : p.pos ≤ X.n) (b : Y.n ≤ p.pos) :
    plant p (X.pair Y) = (plant p X).pair Y := by
  have z : ∀ j i y, p.pos ≤ i → (Y.pin j (i+1) y ↔ Y.pin j i y) := by
    intro j i y h
    exact iff_of_false (no_pin (by omega)) (no_pin (by omega))
  apply plant_pair a rfl (fun j y => z j _ y a) (fun _ _ _ _ => Iff.rfl) _ z
  intro j y _ _ _
  simp only [no_pin (j:=j) (y:=y) b,and_false]

theorem plant_push (a : p.pos ≤ X.n) :
    plant p (X.push B) = (plant p X).push B := by
  have b : p.pos ≤ (X.push B).n := a
  refine ext (by rw [plant_body,push_body,push_body,plant_body])
    (by rw [plant_n b,push_n,push_n,plant_n a]) ?_
  intro j i y l m k d
  rw [plant_body] at d
  rw [push_pin]
  rcases Nat.lt_trichotomy i p.pos with g|rfl|g
  · rw [plant_before b g,push_pin,plant_before a g]
  · rw [plant_at b l m d,source,push_n,push_pin]
    rcases Panel.split y X.body.size with u|⟨y,rfl⟩
    · rw [push_body,Panel.left _ _ u,plant_at a l m u,source]
    rw [push_size] at d
    rw [push_body,Panel.across _ m X.pos (by omega)]
    have bad : ¬(plant p X).pin j p.pos (X.body.size+y) := by
      intro e
      have u := ((plant p X).dom e).2.2.2
      rw [plant_body] at u;omega
    have wrong : ¬X.pin j p.pos (X.body.size+y) := by
      intro e;have := (X.dom e).2.2.2;omega
    simp [bad,wrong,Nat.ne_of_gt X.pos,Nat.ne_of_gt l]
  cases i with
  | zero => omega
  | succ i => rw [plant_after a (by omega),plant_after b (by omega),push_pin]

instance (h : Nat) : Places (Piece h) where
  ar := Piece.n
  graft := Piece.pair
  ins := plant
  ar_graft := pair_n
  ar_ins _ _ a := plant_n a
  switch _ _ _ a b := plant_switch a b
  hit _ _ _ a b c := plant_hit a b c
  miss _ _ _ a b := plant_miss a b

end Piece
end Frame
