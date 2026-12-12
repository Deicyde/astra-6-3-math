import PivotRoom

/-! Three executable requests, each charged to a strictly descending path. -/
namespace FiniteCopy

structure Action where
  pivot : Nat
  row : Nat
  digit : Nat
  through : Nat
  deriving Repr, DecidableEq

namespace Action
open Graph
variable {A : Action} {G : Graph} {h a d r y n t : Nat}

def result (A : Action) (G : Graph) : Graph := G.copy A.pivot A.row A.through

def digits (A : Action) (h : Nat) (G : Graph) :=
  G.route h A.pivot A.row A.digit A.through

structure Valid (A : Action) (G : Graph) : Prop where
  pos : 0 < A.row
  pivot : G.Edge A.row A.pivot G.last
  digit : 0 < A.digit
  before : G.last ≤ A.through
  fits : A.through+1 ≤ G.last + (G.last-A.pivot)*A.digit

theorem Valid.forest (ok : A.Valid G) (f : G.Forest) : (A.result G).Forest :=
  f.copy ok.pos ok.pivot _

theorem Valid.below (ok : A.Valid G) (f : G.Forest) : (A.result G).Below G :=
  f.copy_below_word ok.pivot ok.before

theorem Valid.path (ok : A.Valid G) (f : G.Forest) (ht : G.Height h) :
    G.Path (A.digits h G) (A.result G) :=
  f.route_path ht ok.pos ok.pivot ok.digit ok.fits

theorem digits_ne (A : Action) (G : Graph) (h : Nat) : A.digits h G ≠ [] :=
  route_ne _ _ _ _ _ _

def allocate (G : Graph) (h n : Nat) : Action :=
  ⟨G.parent h, h, n+1, head (G.parent h) G.last n⟩

def invoke (G : Graph) (a r : Nat) : Action := ⟨a, r, 1, G.last⟩

def opening (G : Graph) (a r t : Nat) : Action := ⟨a, r, 1, shift a G.last t⟩

theorem allocate_valid (f : G.Forest) (pos : 0 < h)
    (room : G.Room h G.last (d+1)) (n : Nat) : (allocate G h n).Valid G := by
  have hit := (room.at_parent f).1
  refine ⟨pos, hit, Nat.zero_lt_succ _, head_le _ _ _, ?_⟩
  change head (G.parent h) G.last n + 1 ≤ G.last + (G.last - G.parent h) * (n+1)
  have lt := hit.lt
  rw [Nat.mul_succ, head]
  omega

theorem invoke_valid (pos : 0 < r) (hit : G.Edge r a G.last) :
    (invoke G a r).Valid G := by
  refine ⟨pos, hit, Nat.zero_lt_succ 0, Nat.le_refl _, ?_⟩
  have ab := hit.lt
  change G.last + 1 ≤ G.last + (G.last-a)*1
  rw [Nat.mul_one]
  omega

theorem opening_valid (pos : 0 < r) (hit : G.Edge r a G.last)
    (atToken : G.Edge r a t) (before : t < G.last) :
    (opening G a r t).Valid G := by
  have at' := Nat.le_of_lt atToken.lt
  refine ⟨pos, hit, Nat.zero_lt_succ 0, shift_ge hit.lt at', ?_⟩
  change shift a G.last t + 1 ≤ G.last + (G.last-a)*1
  rw [shift, if_neg (Nat.not_lt_of_ge at'), Nat.mul_one]
  omega

end Action

end FiniteCopy
