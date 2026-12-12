import FrameRealization
import FrameArrays

namespace Frame

/-- Literal Bashicu diagonals of any width and at least two rows.
This proof uses the place calculus and observation closure. -/
theorem diagonal (h width : Nat) : Terminates (K (h+2) width) := by
  cases width with
  | zero => exact empty
  | succ m => exact k_win (Profile.diagonal h m)

end Frame

#print axioms Frame.Local.certificate
#print axioms Frame.observe_congr
#print axioms Frame.records_eq
#print axioms Frame.rows_trans
#print axioms Frame.rows_down
#print axioms Frame.policy_mirrors
#print axioms Frame.Profile.complete
#print axioms Frame.Profile.supply
#print axioms Frame.Profile.diagonal
#print axioms Frame.diagonal
