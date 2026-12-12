import PivotSequent

/-! Elimination of sequent rules into commands, including the exact number
of rows requested by the compiler. -/
namespace FiniteCopy.Proof
open Formula

def compile (R : Arithmetic) : Proof → Code
  | .ident Γ A => Code.identity (.plain A :: .plain A.kont :: Γ.slots) A
  | .select _ is p => .select is (p.compile R)
  | .cut Γ A p q => Code.cut Γ.slots A (p.compile R) (q.compile R)
  | .negR Γ A B p => Code.right Γ.slots A B (p.compile R)
  | .negL Γ A B t p q => Code.left Γ.slots A B t (p.compile R) (q.compile R)
  | .comp Γ D p => Comprehension.build Γ.slots D (p.compile R)
  | .ind Γ X t b s g => .induct Γ.slots X t (b.compile R) (s.compile R) (g.compile R)
  | .refl Γ t => .refl t
      (Code.identity (.plain (.eqn t t) :: .plain (kont (.eqn t t)) :: Γ.slots) (.eqn t t))
  | .defn Γ i args =>
      let E := SQ.equation R i args
      .eqAx i args (Code.identity (.plain E :: .plain E.kont :: Γ.slots) E)
  | .zero .. => .impossible
  | .inj Γ x y =>
      let E := eqn x y
      .pred (Code.identity (.plain E :: .plain E.kont :: Γ.slots) E)
  | .subst _ d A _ _ p => .cast (d.assume A) (p.compile R)

theorem compile_rows (R : Arithmetic) (p : Proof) : (p.compile R).maxRow = p.rows := by
  induction p <;>
    simp_all only [compile,rows,Code.identity_max,Code.maxRow,Code.cut_max,
      Code.right_max,Code.left_max,Comprehension.build_max]
  omega

variable {R : Arithmetic} {p : Proof} {Γ : Sequent}

theorem matchCtx (ih : p.check R = true → Proves R (p.conclusion R).slots (p.compile R))
    (eq : p.check R = true ∧ p.conclusion R = Γ) : Proves R Γ.slots (p.compile R) := by
  rw [←eq.2]; exact ih eq.1

theorem identity_step (A : Source) (Γ : Sequent) :
    Proves R (.plain A :: .plain A.kont :: Γ.slots)
      (Code.identity (.plain A :: .plain A.kont :: Γ.slots) A) :=
  Code.identity_ok List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)

theorem compile_ok (p : Proof) (ok : p.check R = true) :
    Proves R (p.conclusion R).slots (p.compile R) := by
  induction p with
  | ident Γ A => exact identity_step A Γ
  | select Γ is p ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    have h := matchCtx ih ok
    rw [Sequent.slots_pick] at h
    exact .select is h
  | cut Γ A p q ih jh =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact Code.cut_ok (A := A) (Γ := Γ.slots) (matchCtx ih ok.1) (matchCtx jh ok.2)
  | negR Γ A B p ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    have h := matchCtx ih ok
    rw [SQ.body_slots] at h
    exact Code.right_ok h
  | negL Γ A B t p q ih jh =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact Code.left_ok (A := A) (B := B) (Γ := Γ.slots) (p := t)
      (matchCtx ih ok.1) (matchCtx jh ok.2)
  | comp Γ D p ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    have h := matchCtx ih ok
    rw [SQ.comp_slots] at h
    exact Comprehension.build_ok h
  | ind Γ X t b s g ih jh kh =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    have h := matchCtx jh ok.1.2
    rw [SQ.step_slots] at h
    exact .induct (Γ := Γ.slots) (X := X) (t := t)
      (matchCtx ih ok.1.1) h (matchCtx kh ok.2)
  | refl Γ t => exact .refl (t := t) (identity_step (.eqn t t) Γ)
  | defn Γ i args => exact .eqAx (i := i) (args := args) (identity_step (SQ.equation R i args) Γ)
  | zero Γ x => exact .impossible x
  | inj Γ x y => exact .pred (x := x) (y := y) (identity_step (.eqn x y) Γ)
  | subst Γ d A x y p ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    have h := matchCtx ih ok
    rw [SQ.replace_slots] at h
    rw [conclusion, Sequent.slots_cons, SQ.replace_slots]
    exact .cast (x := x) h

theorem accepted (ok : p.accepts R Γ = true) : Proves R Γ.slots (p.compile R) := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact matchCtx p.compile_ok ok

end FiniteCopy.Proof
