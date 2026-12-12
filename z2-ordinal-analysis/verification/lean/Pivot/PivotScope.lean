import PivotFrames

/-! A substitution-stable restriction on comprehension formulas.
The budget controls the size of the active logical rows separately.
The instance list retains actual formulas, including all binders. -/
namespace FiniteCopy

structure ScopeLimit where
  budget : Nat
  allows : Source → Prop
  closed : ∀ {D}, allows D → ∀ s : Ren, allows (D.sub s.lift)

def ScopeLimit.all (b : Nat) : ScopeLimit :=
  ⟨b, fun _ => True, fun _ _ => trivial⟩

instance : Coe Nat ScopeLimit := ⟨ScopeLimit.all⟩

namespace Proof
def instances : Proof → List Source
  | .ident .. | .refl .. | .defn .. | .zero .. | .inj .. => []
  | .select _ _ p | .negR _ _ _ p | .subst _ _ _ _ _ p => p.instances
  | .cut _ _ p q | .negL _ _ _ _ p q => p.instances ++ q.instances
  | .comp _ D p => D::p.instances
  | .ind _ _ _ b s g => b.instances ++ (s.instances ++ g.instances)

def within (k : ScopeLimit) : Proof → Prop
  | .ident .. | .refl .. | .defn .. | .zero .. | .inj .. => True
  | .select _ _ p | .negR _ _ _ p | .subst _ _ _ _ _ p => p.within k
  | .cut _ _ p q | .negL _ _ _ _ p q => p.within k ∧ q.within k
  | .comp _ D p => k.allows D ∧ p.within k
  | .ind _ _ _ b s g => b.within k ∧ s.within k ∧ g.within k

theorem within_iff (p : Proof) (k : ScopeLimit) :
    p.within k ↔ ∀ D ∈ p.instances, k.allows D := by
  induction p <;> simp_all only [within, instances, List.forall_mem_append,
    List.forall_mem_cons] <;> simp

theorem within_all (p : Proof) (b : Nat) : p.within (ScopeLimit.all b) :=
  (p.within_iff _).mpr (fun _ _ => trivial)

/-- The least substitution-stable class containing the input matrices.
A single lifted substitution fixes the distinguished pair at index 0. -/
def origin (p : Proof) (b : Nat) : ScopeLimit where
  budget := b
  allows D := ∃ M ∈ p.instances, ∃ s : Ren, D = M.sub s.lift
  closed := by
    rintro _ ⟨M,h,s,rfl⟩ t
    exact ⟨M,h,s.comp t,by rw [Formula.sub_sub,Sub.lift_comp]⟩

theorem within_origin (p : Proof) (b : Nat) : p.within (p.origin b) := by
  apply (within_iff _ _).mpr
  intro D h
  refine ⟨D,h,unity,?_⟩
  rw [show unity.lift = unity from Sub.rename_lift id,Formula.unity]

theorem origin_le {p : Proof} {k : ScopeLimit} (w : p.within k)
    {b : Nat} {D : Source} (h : (p.origin b).allows D) : k.allows D := by
  obtain ⟨M,m,s,rfl⟩ := h
  exact k.closed ((within_iff _ _).mp w M m) s

end Proof
end FiniteCopy
