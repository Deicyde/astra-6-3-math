import FramePolicies
import PivotPatterns

/-! Countability of the finite data queried in the closure proof.
These codes are used to enumerate witnesses. They have no role in
the order or the copying rule. -/
namespace Frame.Finite
open FiniteCopy.Ranks
noncomputable section

def ink (h m n : Nat) (f : Ink) :=
  vec (fun j => vec (fun i => vec (fun y => bit (f j i y)) n) m) h

def tile (X : Piece h) :=
  pair X.n (pair X.body.size (pair (ink (h+2) X.body.size X.body.size X.body.E)
                                    (ink (h+2) X.n X.body.size X.pin)))

def group : Chunk (Piece h) → Nat
  | .one X => pair (tile X) 0
  | .more X q => pair (tile X) (group q + 1)

def chain : Spine (Piece h) → Nat
  | .last Q => pair (group Q) 0
  | .head Q P => pair (group Q) (chain P+1)

variable {h m n i j y : Nat} {f g : Ink} {X Y : Piece h} {Q V : Chunk (Piece h)}
  {P R : Spine (Piece h)}

theorem read (k : ink h m n f = ink h m n g) (a : j < h) (b : i < m) (c : y < n) :
    f j i y ↔ g j i y :=
  let e := vec_eq (vec_eq (vec_eq k _ a) _ b) _ c
  ⟨bit_true e,bit_true e.symm⟩

theorem tile_eq (m : tile X = tile Y) : X = Y := by
  obtain ⟨n,w⟩ := pair_eq m
  obtain ⟨s,z⟩ := pair_eq w
  obtain ⟨b,p⟩ := pair_eq z
  rw [←s] at b p
  rw [←n] at p
  apply Piece.ext _ n
  · exact fun _ _ _ _ a x y => read p a x y
  apply Panel.ext s
  intro j x y l u v
  exact read b l (by omega) v

theorem group_eq (m : group Q = group V) : Q = V := by
  induction Q generalizing V with
  | one X =>
    cases V with
    | one Y => exact congrArg Chunk.one (tile_eq (pair_eq m).1)
    | more _ _ => have w := (pair_eq m).2;omega
  | more X Q ih =>
    cases V with
    | one Y => have w := (pair_eq m).2;omega
    | more Y V =>
      obtain ⟨r,s⟩ := pair_eq m
      rw [tile_eq r,ih (Nat.succ.inj s)]

theorem chain_eq (m : chain P = chain R) : P = R := by
  induction P generalizing R with
  | last X =>
    cases R with
    | last Y => exact congrArg Spine.last (group_eq (pair_eq m).1)
    | head _ _ => have w := (pair_eq m).2;omega
  | head X P ih =>
    cases R with
    | last Y => have w := (pair_eq m).2;omega
    | head Y R =>
      obtain ⟨r,s⟩ := pair_eq m
      rw [group_eq r,ih (Nat.succ.inj s)]

end
end Frame.Finite
