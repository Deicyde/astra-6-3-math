import PivotGate

/-! The normalizer is parametric in how the sets required by the proof
are obtained. Supplying realizers is enough, even for comprehension
instances occurring above arbitrary cuts. -/
namespace FiniteCopy.Proof

variable {R : Arithmetic} {k : Nat} {Γ : Sequent} {p : Proof} {A : Source}
  {u v : List Source}

def Supply (R : Arithmetic) (k : Nat) (u : List Source) :=
  ∀ D ∈ u, Provides R k D

def Supply.first (w : Supply R k (A::u)) : Provides R k A :=
  w _ List.mem_cons_self

def Supply.rest (w : Supply R k (A::u)) : Supply R k u :=
  fun _ m => w _ (List.mem_cons_of_mem _ m)

def Supply.left (w : Supply R k (u++v)) : Supply R k u :=
  fun _ m => w _ (List.mem_append.mpr (.inl m))

def Supply.right (w : Supply R k (u++v)) : Supply R k v :=
  fun _ m => w _ (List.mem_append.mpr (.inr m))

def useSupply (a : p.check R = true → Supply R k p.instances →
    Resolves R k (p.conclusion R)) (q : p.check R = true ∧ p.conclusion R = Γ)
    (l : Supply R k p.instances) : Resolves R k Γ := by
  rw [←q.2]
  exact a q.1 l

def byTables (R : Arithmetic) (k : Nat) (p : Proof) :
    p.check R = true → Supply R k p.instances → Resolves R k (p.conclusion R) := by
  intro ok b
  cases p with
  | ident Γ A => exact .ident A
  | select Γ is p =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .select is (useSupply (byTables R k p) ok b)
  | cut Γ A p q =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [instances] at b
    exact .cut (useSupply (byTables R k p) ok.1 b.left) (useSupply (byTables R k q) ok.2 b.right)
  | negR Γ A B p =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .negR (useSupply (byTables R k p) ok b)
  | negL Γ A B u p q =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [instances] at b
    exact .negL u (useSupply (byTables R k p) ok.1 b.left) (useSupply (byTables R k q) ok.2 b.right)
  | comp Γ D p =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [instances] at b
    exact b.first.comp (useSupply (byTables R k p) ok b.rest)
  | ind Γ X t u v w =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [instances] at b
    exact .ind X t (useSupply (byTables R k u) ok.1.1 b.left)
      (useSupply (byTables R k v) ok.1.2 b.right.left)
      (useSupply (byTables R k w) ok.2 b.right.right)
  | refl _ x => exact .refl x
  | defn _ i args => exact .defn i args
  | zero _ x => exact .zero x
  | inj _ x y => exact .inj x y
  | subst Γ d A x y p =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .subst d A x y (useSupply (byTables R k p) ok b)
termination_by structural p

def applyTables (ok : p.accepts R Γ = true) (w : Supply R k p.instances)
    (b : ∀ a ∈ Γ, a.formula.rank+1 ≤ k+2) : Tiny R k Γ :=
  (useSupply (byTables R k p) (parts ok) w).close b

theorem applyTables_height (ok : p.accepts R Γ = true) (w : Supply R k p.instances)
    (b : ∀ a ∈ Γ, a.formula.rank+1 ≤ k+2) (l : 3 ≤ k) :
    (applyTables ok w b).raw.seedHeight ≤ k+4 := by
  have c := (applyTables ok w b).cost
  change _ ≤ k+2 at c
  rw [seedHeight]
  omega

def askTables {a : Nat} (ok : p.accepts R [rhs (asksZero a)] = true) (l : 3 ≤ k)
    (w : Supply (Expand.system R a) k (p.instances.map (Expand.form a))) :
    Tiny (Expand.system R a) k [rhs Search.total] :=
  applyTables (extended ok) (by rw [Expand.instances];exact w)
    (by
      intro x h
      rw [List.mem_singleton] at h
      subst x
      change 2+1 ≤ _
      omega)

theorem Tiny_height {R : Arithmetic} (l : 3 ≤ k) (t : Tiny R k Γ) :
    t.raw.seedHeight ≤ k+4 := by
  have c := t.cost
  change _ ≤ k+2 at c
  rw [seedHeight]
  omega

end FiniteCopy.Proof
