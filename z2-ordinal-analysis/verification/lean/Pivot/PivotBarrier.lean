import PivotNormalize
import PivotExtract

/-! Height lower bounds on the comprehension instances themselves,
without bounds on logical cuts, arithmetical terms or proof length. -/
namespace FiniteCopy

theorem Matrix.seed_step (h : Nat) :
    Matrix.Earlier (YesMetaZFC.BMS.seed h) (YesMetaZFC.BMS.seed (h+1)) :=
  ⟨⟨h,[],rfl⟩,⟨h+1,[],rfl⟩,Matrix.lex_of_below (Graph.clique_forest _ _)
    (Graph.clique_forest _ _) (Matrix.seed_display h) (Matrix.seed_display _)
    (Graph.clique_below_seed _ _)⟩

theorem Matrix.Earlier.loosen {M : YesMetaZFC.BMS.BMSArray} {h k : Nat}
    (a : Matrix.Earlier M (YesMetaZFC.BMS.seed h)) (l : h ≤ k) :
    Matrix.Earlier M (YesMetaZFC.BMS.seed k) := by
  induction l with
  | refl => exact a
  | step n ih => exact ih.trans (Matrix.seed_step _)

namespace Proof
open Search Matrix YesMetaZFC.BMS

theorem demand_spec (p : Proof) (k : Nat) :
    p.demand ≤ k ↔ ∀ D ∈ p.instances, D.rank+1 ≤ k := by
  induction p <;> simp_all only [instances,demand,Nat.max_le,List.forall_mem_append,
    List.forall_mem_cons] <;> simp

variable {R : Arithmetic} {p : Proof} {w : List Nat} {e i h : Nat} {g : Nat → Nat}
  {b : Nat → Nat → Nat}

def compMatrix (R : Arithmetic) (e : Nat) (p : Proof) (w : List Nat) :=
  (p.compress R (question e)).matrix R e w

theorem comp_descent (ok : p.accepts R (question e) = true)
    (leg : History.Legal R.lang e (w++[i])) :
    let M := p.compMatrix R e w
    let N := p.compMatrix R e (w++[i])
    let d := (p.compress R (question e)).issued R e w i
    d ≠ [] ∧ play M d = N ∧ N ≠ [] ∧ Earlier N M ∧ Earlier M (seed p.compHeight) := by
  obtain ⟨pr,_,le⟩ := compress_word ok
  obtain ⟨a,b,c,d,f,l,t⟩ := bm4_descent pr leg
  exact ⟨d,f,c,⟨b,a,l⟩,Matrix.Earlier.loosen ⟨a,⟨_,[],rfl⟩,t⟩ le⟩

theorem comp_extract (q : Equations R) (s : BooleanTest R) (v : R.lang.Primitive)
    (ok : p.accepts R [rhs total] = true) (post : PR2 Nat.succ b)
    (r : ∀ n i, First R n i → g n = b n i) : PR (duration p.compHeight) g := by
  obtain ⟨pr,_,le⟩ := compress_total ok
  exact (clock_order (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)).mpr le |>.trans
    (extract_result q s v pr post r)

theorem comp_barrier (q : Equations R) (s : BooleanTest R) (v : R.lang.Primitive)
    (ok : p.accepts R [rhs total] = true)
    (spec : ∀ n i, live R n i = 0 → EmptyAt h n i) : h < p.compHeight := by
  obtain ⟨pr,_,le⟩ := compress_total ok
  exact Nat.lt_of_lt_of_le (height_barrier q s v pr spec) le

theorem comp_occurrence (high : 7 ≤ h) (l : h < p.compHeight) :
    ∃ D ∈ p.instances, h ≤ D.rank+4 := by
  apply Classical.byContradiction
  intro no
  have a := (demand_spec p (h-4)).mpr (by
    intro D m
    have t : ¬ h ≤ D.rank+4 := fun e => no ⟨D,m,e⟩
    omega)
  unfold compHeight at l
  omega

/-- Quantification is over the comprehension formulas of the ORIGINAL
derivation. Neither logical complexity elsewhere nor cuts can pay this cost. -/
theorem necessary_comprehension (q : Equations R) (s : BooleanTest R) (v : R.lang.Primitive)
    (ok : p.accepts R [rhs total] = true)
    (spec : ∀ n i, live R n i = 0 → EmptyAt h n i) (high : 7 ≤ h) :
    ∃ D ∈ p.instances, h ≤ D.rank+4 :=
  comp_occurrence high (comp_barrier q s v ok spec)

end Proof
end FiniteCopy
