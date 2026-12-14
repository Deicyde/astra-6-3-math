/-
The only formal part of this project. The imported proof is due to
Nathanael Ackerman, Cameron Freer and Robin Knight. See README.md for
the locked source, proof credits and the interpretation of the types.
-/
import Palomar.Solution
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smoothings

variable (R : ℕ → Type 1)

/-- A symbol of arity n belongs to R n. There are no function symbols. -/
def relational : FirstOrder.Language := ⟨fun _ => Empty, R⟩

instance : (relational R).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

abbrev Sentence := (relational R).BoundedFormulaInf ℕ Empty 0
abbrev Table (D : Type) := (Σ t : (Σ n, R n), Fin t.1 → D) → Bool

def Models (φ : Sentence R) {D : Type} (x : Table R D) : Prop :=
  letI : (relational R).Structure D := {
    funMap := fun f => isEmptyElim f
    RelMap := fun {n} s a => x ⟨⟨n, s⟩, a⟩ = true
  }
  FirstOrder.Language.BoundedFormulaInf.Realize (M := D) φ Empty.elim Fin.elim0

def Same (x y : Table R ℕ) : Prop :=
  ∃ p : ℕ ≃ ℕ, ∀ n (s : R n) (a : Fin n → ℕ),
    x ⟨⟨n, s⟩, a⟩ = y ⟨⟨n, s⟩, fun i => p (a i)⟩

def onModels (φ : Sentence R) : Setoid {x : Table R ℕ // Models R φ x} :=
  Setoid.comap Subtype.val (⟨Same R, PalomarChallenge.isomorphic_equivalence R⟩ :
    Setoid (Table R ℕ))

/-- Spectrum, finite-model exclusion and thinness for one and the same sentence. -/
def Good (S : ℕ → Type 1) (φ : Sentence S) : Prop :=
  Cardinal.mk (Quotient (onModels S φ)) = Cardinal.aleph 1 ∧
  (∀ n (x : Table S (Fin n)), ¬ Models S φ x) ∧
  ¬ ∃ P : Set (Table S ℕ), P.Nonempty ∧ Perfect P ∧
    (∀ x ∈ P, Models S φ x) ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ¬ Same S x y

/-- V in the general form used in Appendix A. -/
def V : Prop :=
  ∃ (S : ℕ → Type 1) (_ : Countable (Σ n, S n)) (φ : Sentence S), Good S φ

theorem spectrum : V := PalomarChallenge.independent_challenge

open FirstOrder.Language VaughtConjecture.Knight

/-- V for the particular stage-ω sentence used in Appendix C.
This specialization uses the ingredients of Palomar/Solution.lean directly. -/
theorem specific : Good knightLang.Relations knightSentence := by
  change Cardinal.mk (PalomarChallenge.IsoClasses knightLang.Relations knightSentence) =
      Cardinal.aleph (1 : Ordinal) ∧
    PalomarChallenge.NoFiniteModels knightLang.Relations knightSentence ∧
    PalomarChallenge.NoPerfectAntichain knightLang.Relations knightSentence
  refine ⟨?_, ?_, ?_⟩
  · unfold PalomarChallenge.IsoClasses
    rw [PalomarChallenge.knight_modelSetoid_eq]
    exact ExpansionDomainEndpoint.natModelSpectrum_eq_aleph_one
  · intro n x hx
    have h : x ∈ ModelsOfOn (α := Fin n) knightSentence := hx
    rw [hasNoFiniteModels_knightSentence n] at h
    exact h
  · rintro ⟨P, hP, hclosed, hmodels, hpair⟩
    apply ExpansionDomainEndpoint.isThinOnNatModels
    refine ⟨P, hclosed, hP, hmodels, ?_⟩
    intro x hx y hy h
    by_contra hxy
    exact hpair x hx y hy hxy ((PalomarChallenge.isomorphic_iff_library x y).mpr h)

/-- A single replay root for both versions of the input, including its semantic bridge. -/
theorem inputs : V ∧ Countable (Σ n, knightLang.Relations n) ∧
    Good knightLang.Relations knightSentence ∧
    (∀ (M : Type) [knightLang.Structure M], knightSentence.Realize M ↔ IsKnightModel M) :=
  ⟨spectrum, knightLang.countable_relations, specific, fun M _ => realize_knightSentence_iff M⟩

#print axioms PalomarChallenge.independent_challenge
#print axioms inputs

open Lean in
run_cmd do
  for root in #[``PalomarChallenge.independent_challenge, ``inputs] do
    let axs ← collectAxioms root
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Additional axiom {ax} in {root}"
  logInfo "SV: both axiom closures checked."

end Smoothings
