import PivotSymbols

/-! Relocation of symbols commutes with instantiation and the extra
binders of the comprehension rule. -/
namespace FiniteCopy.Expand
open Formula Comprehension

def param (a : Nat) (p : PairArg Unit) : PairArg Unit := ⟨term a p.number,p.set⟩

def ren (a : Nat) (s : Ren) : Ren := ⟨s.cn,fun i => term a (s.num i),s.set⟩

def form (a : Nat) : Source → Source
  | .eqn x y => .eqn (term a x) (term a y)
  | .mem x X => .mem (term a x) X
  | .neg A B => .neg (form a A) (form a B)

def sign (a : Nat) (x : Signed) : Signed := ⟨x.side,form a x.formula⟩
def seq (a : Nat) (Γ : Sequent) : Sequent := Γ.map (sign a)

variable (a : Nat) (s : Ren) (x y : Term) (p : PairArg Unit) (A B : Source)
  (Γ : Sequent) (X : SetExp Unit)

@[simp] theorem term_succ : term a x.succ = (term a x).succ := rfl

theorem term_sub (s : Nat → Term) : term a (x.sub s) =
    (term a x).sub (fun j => term a (s j)) := by
  induction x <;> simp_all only [term,Term.sub]

theorem term_bump : term a x.bump = (term a x).bump := term_sub a x _

theorem ren_lift : ren a s.lift = (ren a s).lift := by
  apply Sub.ext
  · intro;rfl
  · rintro (_|i)
    · rfl
    exact term_bump a _
  rintro (_|i) <;> rfl

theorem ren_single : ren a (Sub.single p) = Sub.single (param a p) := by
  apply Sub.ext
  · intro;rfl
  all_goals rintro (_|i) <;> rfl

theorem form_sub : form a (A.sub s) = (form a A).sub (ren a s) := by
  induction A generalizing s with
  | eqn => simp only [form,sub,term_sub];rfl
  | mem x X => cases X <;> simp only [form,sub,term_sub] <;> rfl
  | neg A B ia ib => simp only [form,sub,ia,ib,ren_lift]

@[simp] theorem form_rank : (form a A).rank = A.rank := by
  induction A <;> simp_all only [form,rank]

@[simp] theorem form_up : form a A.up = (form a A).up := form_sub a _ _

@[simp] theorem form_inst : form a (A.inst p) = (form a A).inst (param a p) := by
  rw [inst,form_sub,ren_single,inst]

@[simp] theorem form_kont : form a A.kont = (form a A).kont := by
  rw [kont,form,form_up];rfl

@[simp] theorem form_raised : form a (raised A) = raised (form a A) := by
  rw [raised,form_sub,ren_lift];rfl

@[simp] theorem form_instance : form a (instanceAt A) = instanceAt (form a A) := by
  rw [instanceAt,form_inst,form_raised,form_raised];rfl

@[simp] theorem form_forward : form a (forward A) = forward (form a A) := by
  rw [forward,form,form_kont,form_instance];rfl

@[simp] theorem form_backward : form a (backward A) = backward (form a A) := by
  rw [backward,form,form_instance];rfl

@[simp] theorem sign_left : sign a (lhs A) = lhs (form a A) := rfl
@[simp] theorem sign_right : sign a (rhs A) = rhs (form a A) := rfl

@[simp] theorem seq_cons (u : Signed) : seq a (u::Γ) = sign a u :: seq a Γ := rfl
@[simp] theorem seq_lift : seq a Γ.lift = (seq a Γ).lift := by
  simp only [seq,Sequent.lift,List.map_map,Function.comp_def,Signed.up,sign,form_up]

@[simp] theorem seq_pick (is : List Nat) : seq a (Γ.pick is) = (seq a Γ).pick is :=
  (indexList_map Γ (lhs truth) (sign a) is).symm

@[simp] theorem seq_body : seq a (SQ.body Γ A B) = SQ.body (seq a Γ) (form a A) (form a B) := by
  rw [SQ.body,seq_cons,seq_cons,seq_lift];rfl

@[simp] theorem seq_comp : seq a (SQ.comp Γ A) = SQ.comp (seq a Γ) (form a A) := by
  simp only [SQ.comp,seq_cons,seq_lift,sign_left,form_forward,form_backward]

@[simp] theorem seq_base : seq a (SQ.base Γ X) = SQ.base (seq a Γ) X := rfl
@[simp] theorem seq_goal : seq a (SQ.goal Γ X x) = SQ.goal (seq a Γ) X (term a x) := rfl

@[simp] theorem seq_step : seq a (SQ.step Γ X) = SQ.step (seq a Γ) X := by
  rw [SQ.step,seq_cons,seq_cons,seq_lift];rfl

@[simp] theorem seq_replace (d : Side) :
    seq a (SQ.replace Γ d A x) = SQ.replace (seq a Γ) d (form a A) (term a x) := by
  rw [SQ.replace,seq_cons,sign]
  dsimp only
  rw [form_inst];rfl

@[simp] theorem form_equation (R : Arithmetic) (i : Nat) (args : List Term) :
    form a (SQ.equation R i args) =
      SQ.equation (system R a) (i+7) (args.map (term a)) := by
  have e : (fun j => (args.map (term a))[j]?.getD (.lit 0)) =
      fun j => term a (args[j]?.getD (.lit 0)) :=
    funext (index_map args (.lit 0) (term a))
  simp only [SQ.equation,Arithmetic.instancePair,form,term_sub,e]
  rfl

end FiniteCopy.Expand
