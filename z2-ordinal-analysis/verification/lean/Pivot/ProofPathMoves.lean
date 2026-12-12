import ProofPathCompare

/-!
Shape transitions of cumulative cut reduction. The indices here are
depths of cut formulas. The calculus checks the side conditions on
sequents. The larger relation here forgets them completely.
-/
namespace FiniteCopy.CutOrder
open Tree

abbrev cut (r : Nat) (a b : Tree) := join (r + 1) a b
abbrev one (a : Tree) := join 0 a stop
abbrev two (a b : Tree) := join 0 a b
abbrev three (a b c : Tree) := join 0 a (two b c)

/-- New tree first. Nonprincipal binary permutation includes moving
through a second cut of smaller depth. The two principal binary cases
correspond to two orders of discharging the arguments. -/
inductive Step : Tree → Tree → Prop where
  | eraseL : Step a (cut r a b)
  | eraseR : Step b (cut r a b)
  | leaf : Step stop (cut r a b)
  | unaryL : Step (one (cut r a e)) (cut r (one a) e)
  | unaryR : Step (one (cut r d a)) (cut r d (one a))
  | binaryL : j < r + 1 →
      Step (join j (cut r a e) (cut r b e)) (cut r (join j a b) e)
  | binaryR : j < r + 1 →
      Step (join j (cut r d a) (cut r d b)) (cut r d (join j a b))
  | ternaryL : Step (three (cut r a e) (cut r b e) (cut r c e)) (cut r (three a b c) e)
  | ternaryR : Step (three (cut r d a) (cut r d b) (cut r d c)) (cut r d (three a b c))
  | principal1 : s < r →
      Step (cut s (cut r (one d) a) (cut r d (one a))) (cut r (one d) (one a))
  | principal12 : s < r → t < r →
      Step (cut s (cut r (one d) a) (cut t (cut r (one d) b) (cut r d (two a b))))
           (cut r (one d) (two a b))
  | principal21 : s < r → t < r →
      Step (cut t (cut r (one d) b) (cut s (cut r (one d) a) (cut r d (two a b))))
           (cut r (one d) (two a b))
  | inLeft : Step u v → Step (join i u b) (join i v b)
  | inRight : Step u v → Step (join i a u) (join i a v)

variable {u v : Tree}

theorem Step.decreases (p : Step u v) : Below u v := by
  induction p with
  | eraseL => exact .left
  | eraseR => exact .right
  | leaf => exact .stop
  | unaryL =>
    exact .lower (Nat.succ_pos _) (.first .left .right) .stop
  | unaryR =>
    exact .lower (Nat.succ_pos _) (.second .left) .stop
  | binaryL l =>
    exact .lower l (.first .left .right) (.first .right .right)
  | binaryR l =>
    exact .lower l (.second .left) (.second .right)
  | ternaryL =>
    exact .lower (Nat.succ_pos _) (.first .left .right)
      (.lower (Nat.succ_pos _) (.first (.underRight .left) .right)
        (.first (.underRight .right) .right))
  | ternaryR =>
    exact .lower (Nat.succ_pos _) (.second .left)
      (.lower (Nat.succ_pos _) (.second (.underRight .left))
        (.second (.underRight .right)))
  | principal1 l =>
    exact .lower (Nat.succ_lt_succ l)
      (.second .left) (.first .left .right)
  | principal12 h k =>
    exact .lower (Nat.succ_lt_succ h) (.second .left)
      (.lower (Nat.succ_lt_succ k) (.second .right) (.first .left .right))
  | principal21 h k =>
    exact .lower (Nat.succ_lt_succ k) (.second .right)
      (.lower (Nat.succ_lt_succ h) (.second .left) (.first .left .right))
  | inLeft _ ih => exact ih.leftMono _ _
  | inRight _ ih => exact ih.rightMono _ _

theorem Step.smaller (p : Step u v) : CutOrder.smaller u v = true :=
  (smaller_iff _ _).mpr p.decreases

theorem Step.wf : WellFounded Step :=
  Subrelation.wf (fun {_ _} p => p.decreases) CutOrder.wf

end FiniteCopy.CutOrder

#print axioms FiniteCopy.CutOrder.Step.decreases
#print axioms FiniteCopy.CutOrder.Step.smaller
#print axioms FiniteCopy.CutOrder.Step.wf
