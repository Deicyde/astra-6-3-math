import TriangleCorrespondence
import RowLimit

/-! Calibration of an unrestricted, weighted copying game against the
same generated ordinal and Hilbert-theory ordinal as the reference proofs. -/
namespace FiniteCopy.Triangle
open YesMetaZFC.BMS StabilityFrame Z2BM4 BMSBounds

local instance referenceOrder : IsWellOrder GeneratedArray GeneratedStrictDescent where
  wf := bm4WellOrdered.wellFounded
  trichotomous x y f g := (bm4WellOrdered.trichotomy x y).resolve_right (fun s => s.elim f g)

variable {X : Option Triangle} {M : GeneratedArray}

theorem Corresponds.eq_rank (r : Corresponds X M) : level X = matrixRank M := by
  induction X using wellFounded.induction generalizing M with
  | h X ih =>
    apply le_antisymm
    · apply level_le
      intro Y l
      obtain ⟨N,v,z⟩ := r.forward l
      rw [ih _ l z]
      exact (Ordinal.typein_lt_typein GeneratedStrictDescent).mpr v
    · unfold matrixRank
      rw [←IsWellFounded.rank_eq_typein,IsWellFounded.rank_eq]
      apply Ordinal.iSup_le
      rintro ⟨N,v⟩
      apply Order.succ_le_iff.mpr
      obtain ⟨Y,l,z⟩ := r.backward v
      rw [IsWellFounded.rank_eq_typein]
      exact (ih _ l z).symm.trans_lt (lower l)

theorem boundary_eq (h : Nat) : boundary h = rowLimit h := by
  rw [rowLimit_eq_seedRank]
  have e : Corresponds (some (uniform (h+1) 1)) (Item1Reduction.Oracle.seedMatrix (h+1)) :=
    ⟨Graph.clique_forest _ _,Matrix.Exact.seed _⟩
  exact e.eq_rank

theorem diagonal_eq (h b : Nat) : (uniform h b).rank = matrixRank (diagonal h b) := by
  have e : Corresponds (some (uniform h b)) (diagonal h b) :=
    ⟨Graph.clique_forest _ _,(Matrix.Exact.seed (h+1)).choose_spec.1.native_exact
      (Graph.clique_forest _ _) (native_clique h b)⟩
  exact e.eq_rank

theorem calibration (A : Triangle) (h : Nat) :
    A.rank < rowLimit h ↔ A.height ≤ h := by
  rw [←boundary_eq,height_cut]

theorem row_spectrum (h : Nat) (o : Ordinal.{0}) :
    (∃ A : Triangle, A.height=h+1 ∧ A.rank=o) ↔ rowLimit h ≤ o ∧ o < rowLimit (h+1) := by
  rw [spectrum,boundary_eq,boundary_eq]

theorem clique_sup (h : Nat) :
    (⨆ b, Order.succ (uniform h b).rank) = rowLimit h := by
  simp only [diagonal_eq]
  exact (rowLimit_eq_iSup_diagonal h).symm

theorem cofinal : (⨆ h, boundary h) = z2Ordinal := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro h
    rw [boundary_eq]
    exact (rowLimit_lt_z2Ordinal h).le
  rw [Z2BM4.z2_eq_bm4]
  change Ordinal.type GeneratedStrictDescent ≤ _
  by_contra! l
  obtain ⟨a,e⟩ := Ordinal.typein_surj GeneratedStrictDescent l
  let h := HeightDescent.height_l a.val
  have bound : matrixRank a < rowLimit h := by
    rw [rowLimit_eq_seedRank]
    exact (Ordinal.typein_lt_typein _).mpr ((rows_iff_below_seed h a).mp (le_refl _))
  rw [←boundary_eq] at bound
  exact (not_le_of_gt bound) ((Ordinal.le_iSup boundary h).trans_eq e.symm)

/-- The entire ordinal is the range of the free reachability rank,
including 0 for the empty triangle. -/
theorem full_spectrum (o : Ordinal.{0}) :
    (∃ X, level X = o) ↔ o < z2Ordinal := by
  constructor
  · rintro ⟨_|A,rfl⟩
    · rw [empty]
      exact (positive (uniform 1 1)).trans
        ((boundary_eq 0).trans_lt (rowLimit_lt_z2Ordinal 0))
    exact ((calibration A A.height).mpr le_rfl).trans (rowLimit_lt_z2Ordinal _)
  rw [←cofinal,Ordinal.lt_iSup_iff]
  rintro ⟨h,l⟩
  obtain ⟨X,_,e⟩ := level_range (X:=some (uniform (h+1) 1)) l
  exact ⟨X,e⟩

#print axioms FiniteCopy.Triangle.calibration
#print axioms FiniteCopy.Triangle.row_spectrum
#print axioms FiniteCopy.Triangle.clique_sup
#print axioms FiniteCopy.Triangle.full_spectrum

end FiniteCopy.Triangle
