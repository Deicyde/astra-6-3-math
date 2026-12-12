import PivotHierarchy
import TriangleMax

/-!
Linear clocks started at an arbitrary complete triangle.
The parameter b is the last vertex, so its width in the paper is b+1.
Rows are numbered with the auxiliary order at zero.
-/
namespace FiniteCopy
open Graph

def widthStart (h b : Nat) :=
  Matrix.play (YesMetaZFC.BMS.seed (h+1)) [b]

def widthEmpty (h b x t : Nat) :=
  Matrix.play (widthStart h b) (linear x t) = []

variable {G : Graph} {b c h x y t u : Nat}

theorem widthExact (h b : Nat) : Matrix.Exact (clique h b) (widthStart h b) :=
  (Matrix.Exact.seed (h+1)).choose_spec.1.native_exact (clique_forest _ _) (native_clique h b)

theorem widthIff : widthTime h b x ≤ t ↔ widthEmpty h b x t := width_iff

theorem widthDone (h b x : Nat) : widthEmpty h b x (widthTime h b x) :=
  widthIff.mp (Nat.le_refl _)

theorem widthMin (d : widthEmpty h b x t) : widthTime h b x ≤ t := widthIff.mpr d

theorem widthSafe : Safe (clique h b) x t ↔ widthEmpty h b x t :=
  ⟨fun s => s.empty (clique_forest _ _) (widthExact h b),
   fun d => greedy_budget (clique_forest _ _) (widthExact h b) (Same.refl _).initial d⟩

noncomputable def widthClock (h b x : Nat) := x + widthTime h b x

theorem widthGrowing (h b : Nat) : Growing (widthClock h b) :=
  ⟨fun x => Nat.add_le_add_left (width_pos h b x) x,
   fun _ _ l => Nat.add_le_add l (width_mono (Nat.le_refl h) (Nat.le_refl b) l)⟩

theorem widthMeter (h b x : Nat) :
    Meter (clique h b) h x (widthClock h b x - x) := by
  unfold widthClock
  rw [Nat.add_sub_cancel_left]
  exact ⟨clique_forest _ _,clique_height _ _,(width_cap h b x).safe⟩

theorem Tail.width {P B : Graph} {H D : Nat} (u : Tail P (clique h b) B)
    (m : Meter B H x (D-x)) : Meter P H (widthClock h b x) (D-widthClock h b x) :=
  u.spend m (clique_forest _ _) (widthExact h b) (widthDone h b x)
    (fun _ l e => Nat.not_le_of_lt l (widthMin e))

end FiniteCopy
