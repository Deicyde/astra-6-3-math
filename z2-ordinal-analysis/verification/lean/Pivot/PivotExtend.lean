import PivotRename

/-! Extension of a whole accepted sequent proof. No arithmetic
requirements on the old language beyond a primitive recursive joint
evaluator are needed for the quantitative applications. -/
namespace FiniteCopy.Expand

def tree (a : Nat) : Proof → Proof
  | .ident Γ A => .ident (seq a Γ) (form a A)
  | .select Γ is p => .select (seq a Γ) is (tree a p)
  | .cut Γ A p q => .cut (seq a Γ) (form a A) (tree a p) (tree a q)
  | .negR Γ A B p => .negR (seq a Γ) (form a A) (form a B) (tree a p)
  | .negL Γ A B u p q =>
      .negL (seq a Γ) (form a A) (form a B) (param a u) (tree a p) (tree a q)
  | .comp Γ D p => .comp (seq a Γ) (form a D) (tree a p)
  | .ind Γ X t b s g => .ind (seq a Γ) X (term a t) (tree a b) (tree a s) (tree a g)
  | .refl Γ t => .refl (seq a Γ) (term a t)
  | .defn Γ i args => .defn (seq a Γ) (i+7) (args.map (term a))
  | .zero Γ x => .zero (seq a Γ) (term a x)
  | .inj Γ x y => .inj (seq a Γ) (term a x) (term a y)
  | .subst Γ d A x y p => .subst (seq a Γ) d (form a A) (term a x) (term a y) (tree a p)

variable {R : Arithmetic} {p : Proof} {Γ : Sequent}

theorem tree_conclusion (a : Nat) (p : Proof) :
    (tree a p).conclusion (system R a) = seq a (p.conclusion R) := by
  cases p <;> simp only [tree,Proof.conclusion,seq_cons,sign_left,sign_right,
    form_equation,seq_replace] <;> rfl

theorem tree_ok (a : Nat) (ok : p.check R = true) : (tree a p).check (system R a) = true := by
  induction p with
  | ident | refl | defn | zero | inj => rfl
  | select _ _ _ ih | negR _ _ _ _ ih | comp _ _ _ ih | subst _ _ _ _ _ _ ih =>
    simp only [tree,Proof.check,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
    exact ⟨ih ok.1,by rw [tree_conclusion,ok.2]; simp only [seq_pick,seq_body,seq_comp,seq_replace]⟩
  | cut _ _ _ _ ih jh | negL _ _ _ _ _ _ ih jh =>
    simp only [tree,Proof.check,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
    refine ⟨⟨ih ok.1.1,?_⟩,jh ok.2.1,?_⟩
    · rw [tree_conclusion,ok.1.2];simp only [seq_cons,sign_right,form_inst]
    rw [tree_conclusion,ok.2.2];simp only [seq_cons,sign_left,sign_right,form_inst]
  | ind _ _ _ _ _ _ ih jh kh =>
    simp only [tree,Proof.check,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
    refine ⟨⟨⟨ih ok.1.1.1,?_⟩,jh ok.1.2.1,?_⟩,kh ok.2.1,?_⟩
    · rw [tree_conclusion,ok.1.1.2,seq_base]
    · rw [tree_conclusion,ok.1.2.2,seq_step]
    rw [tree_conclusion,ok.2.2,seq_goal]

theorem accepts (a : Nat) (ok : p.accepts R Γ = true) :
    (tree a p).accepts (system R a) (seq a Γ) = true := by
  have q := Proof.parts ok
  simp only [Proof.accepts,tree_ok a q.1,tree_conclusion,q.2,Bool.and_eq_true,
    decide_eq_true_eq,and_self]

theorem rows (a : Nat) (p : Proof) : (tree a p).rows = p.rows := by
  induction p <;> simp_all only [tree,Proof.rows,Formula.rank,form_rank]

theorem demand (a : Nat) (p : Proof) : (tree a p).demand = p.demand := by
  induction p <;> simp_all only [tree,Proof.demand,form_rank]

theorem instances (a : Nat) (p : Proof) :
    (tree a p).instances = p.instances.map (form a) := by
  induction p <;> simp_all only [tree,Proof.instances,List.map_append,List.map_cons,List.map_nil]

end FiniteCopy.Expand
