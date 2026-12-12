import PivotCutFree

/-! Conservativity of the analytic calculus. Compile every Horn
certificate and every cut-free proof back to the original checker. -/
namespace FiniteCopy
open Formula

variable {R : Arithmetic} {k : ScopeLimit}

def Fact.prove {Γ : Sequent} {A : Source} (p : Fact R Γ A) : Low R k (rhs A::Γ) := by
  cases p with
  | use z m => exact .id z m
  | refl x => exact .refl _
  | equation _ _ => exact .defn _ _
  | @cancel x y p =>
    exact ((Fact.prove p).skip _).eqCut (Low.inj x y)
  | replace A z e p =>
    exact Low.transport (Fact.prove e) A z (Fact.prove p)
termination_by structural p

def CutFree.prove {Γ : Sequent} (p : CutFree R k Γ) : Low R k Γ :=
  match p with
  | .done h f => Low.contract (Fact.prove f) h
  | .zero p => Low.eqCut (Fact.prove p) (Low.zero _)
  | .right h b p => Low.contract (.negR b (CutFree.prove p)) h
  | .left h b u p q =>
    Low.contract (.negL b u (CutFree.prove p) (CutFree.prove q)) h
  | .comp _ b m p => .comp b m (CutFree.prove p)
  | .ind _ _ p q r => .ind (CutFree.prove p) (CutFree.prove q) (CutFree.prove r)
termination_by structural p

def CutFree.read {Γ : Sequent} (p : CutFree R k Γ) : Proof := p.prove.get.raw

theorem CutFree.read_ok {Γ : Sequent} (p : CutFree R k Γ) :
    p.read.accepts R Γ = true ∧ p.read.cutRank = 0 ∧ p.read.atomicUse = true ∧
    p.read.rows ≤ k.budget+2 := ⟨p.prove.get.accepted,p.prove.get.atomic,
      p.prove.get.simple,p.prove.get.cost⟩

theorem CutFree.read_within {Γ : Sequent} (p : CutFree R k Γ) :
    p.read.within k := p.prove.get.within

/-- The same source guarantee after recompiling the analytic proof to
the original proof syntax. The quantifier over D ranges over actual
occurrences, not all formulas below a fixed cost. -/
theorem Proof.read_origin {Γ : Sequent} {p : Proof} (h : p.accepts R Γ = true)
    {D : Source} (m : D ∈ (Proof.eliminateExact h).read.instances) :
    ∃ M ∈ p.instances, ∃ s : Ren, D = M.sub s.lift :=
  (Proof.within_iff _ _).mp (Proof.eliminateExact h).read_within D m

theorem cutFree_iff (R : Arithmetic) (Γ : Sequent) :
    (∃ p : Proof, p.accepts R Γ = true) ↔ ∃ k : Nat, Nonempty (CutFree R k Γ) := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨_,⟨Proof.eliminate h⟩⟩
  rintro ⟨k,⟨q⟩⟩
  exact ⟨q.read,q.read_ok.1⟩

end FiniteCopy

#print axioms FiniteCopy.CutFree.read_ok
#print axioms FiniteCopy.cutFree_iff

#print axioms FiniteCopy.Proof.read_origin
