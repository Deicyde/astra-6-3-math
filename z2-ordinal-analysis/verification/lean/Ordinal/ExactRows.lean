import TriangleCalibration
import Forest

/-!
Identification with the Hilbert-theory supremum of the pinned finite-row
project. No implication about a proof of any specific presentation of
the game in that Hilbert theory is part of these rank statements.
-/
namespace FiniteCopy.Triangle
open BMSBounds

theorem exact_boundary (n : ℕ) (hn : 1 ≤ n) :
    boundary (n+1) = pto n :=
  (boundary_eq (n+1)).trans (pto_eq_next_row n hn).symm

theorem exact_cliques (n : ℕ) (hn : 1 ≤ n) :
    (⨆ b, Order.succ (uniform (n+1) b).rank) = pto n :=
  (clique_sup (n+1)).trans (pto_eq_next_row n hn).symm

theorem below_fragment (A : Triangle) (n : ℕ) (hn : 1 ≤ n) :
    A.rank < pto n ↔ A.height ≤ n+1 := by
  rw [pto_eq_next_row n hn,calibration]

/-- The exact new interval filled by increasing the number of
alternating blocks from n to n+1. -/
theorem fragment_interval (n : ℕ) (hn : 1 ≤ n) (o : Ordinal.{0}) :
    (∃ A : Triangle, A.height=n+2 ∧ A.rank=o) ↔ pto n ≤ o ∧ o < pto (n+1) := by
  rw [pto_eq_next_row n hn,pto_eq_next_row (n+1) (by omega)]
  exact row_spectrum (n+1) o

theorem next_witness (n : ℕ) (hn : 1 ≤ n) :
    ∃ A : Triangle, A.height=n+2 ∧ A.rank=pto n :=
  (fragment_interval n hn _).mpr ⟨le_rfl,pto_strict_at n hn⟩

theorem exact_three_rows :
    (⨆ b, Order.succ (uniform 3 b).rank) = pto 2 :=
  exact_cliques 2 (by decide)

end FiniteCopy.Triangle

#print axioms FiniteCopy.Triangle.exact_boundary
#print axioms FiniteCopy.Triangle.exact_cliques
#print axioms FiniteCopy.Triangle.below_fragment
#print axioms FiniteCopy.Triangle.fragment_interval
#print axioms FiniteCopy.Triangle.next_witness
#print axioms FiniteCopy.Triangle.exact_three_rows
