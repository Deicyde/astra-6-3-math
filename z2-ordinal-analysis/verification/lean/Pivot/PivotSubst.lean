import PivotCode

/-! Substitution is a syntactic operation on proof commands, used below
for the extra binder on a saved continuation. -/
namespace FiniteCopy

abbrev Ren := Sub Unit Unit

variable {α β : Type}

theorem index_map (xs : List α) (z : α) (f : α → β) (i : Nat) :
    (xs.map f)[i]?.getD (f z) = f (xs[i]?.getD z) := by
  rw [List.getElem?_map]
  cases xs[i]? <;> rfl

theorem indexList_map (xs : List α) (z : α) (f : α → β) (is : List Nat) :
    indexList (xs.map f) (f z) is = (indexList xs z is).map f := by
  simp only [indexList, List.map_map, Function.comp_def, index_map]

theorem Arithmetic.instance_sub (R : Arithmetic) (i : Nat) (args : List Term)
    (s : Ren) :
    R.instancePair i (args.map (Term.sub s.num)) =
      (((R.instancePair i args).1).sub s.num, ((R.instancePair i args).2).sub s.num) := by
  have eq : (fun j : Nat => (args.map (Term.sub s.num))[j]?.getD (Term.lit 0)) =
      fun j : Nat => (args[j]?.getD (Term.lit 0)).sub s.num :=
    funext (index_map args (.lit 0) (Term.sub s.num))
  unfold instancePair
  dsimp only
  rw [eq, Term.sub_sub, Term.sub_sub]

theorem Formula.inst_sub (s : Sub α β) (p : PairArg α) (A : Formula α) :
    (A.inst p).sub s = (A.sub s.lift).inst (p.sub s) := by
  rw [inst, inst, sub_sub, sub_sub, Sub.single_comp, Sub.lift_single]

theorem PairArg.num_sub (s : Ren) (t : Term) :
    (numberOnly t).sub s = numberOnly (t.sub s.num) := rfl

def Slot.sub (s : Ren) : Slot Unit → Slot Unit
  | .plain A => .plain (A.sub s)
  | .marker x D => .marker (x.sub s) (D.sub s.lift)

def substCtx (s : Ren) (Γ : Ctx) := Γ.map (Slot.sub s)

theorem subst_cons (s : Ren) (u : Slot Unit) (Γ : Ctx) :
    substCtx s (u::Γ) = u.sub s :: substCtx s Γ := rfl

theorem Slot.wk (u : Slot Unit) : u.sub (Sub.wk Unit) = u.up := by
  cases u with
  | plain => rfl
  | marker x D => cases x <;> rfl

theorem subst_wk (Γ : Ctx) : substCtx (Sub.wk Unit) Γ = raiseCtx Γ := by
  unfold substCtx raiseCtx
  rw [show Slot.sub (Sub.wk Unit) = Slot.up from funext Slot.wk]

theorem subst_raise (s : Ren) (Γ : Ctx) :
    substCtx s.lift (raiseCtx Γ) = raiseCtx (substCtx s Γ) := by
  have step : ∀ u : Slot Unit, u.up.sub s.lift = (u.sub s).up := by
    intro u
    cases u with
    | plain => rw [Slot.up, Slot.sub, Slot.sub, Slot.up, Formula.sub_up]
    | marker x D =>
      rw [Slot.up, Slot.sub, Slot.sub, Slot.up, SetExp.bump_lift, Formula.sub_sub,
        Formula.sub_sub, Sub.lift_comp, Sub.lift_comp, Sub.wk_lift]
  simp only [substCtx, raiseCtx, List.map_map, Function.comp_def, step]

theorem subst_select (s : Ren) (Γ : Ctx) (is : List Nat) :
    substCtx s (selectCtx Γ is) = selectCtx (substCtx s Γ) is :=
  (indexList_map Γ (.plain .truth) (Slot.sub s) is).symm

theorem subst_mark (s : Ren) (D : Source) :
    (newMarker D).sub s.lift = newMarker (D.sub s.lift) := by
  rw [newMarker, Slot.sub, Formula.sub_sub, Sub.lift_comp, Sub.wk_lift,
    newMarker, Formula.sub_sub, Sub.lift_comp]
  rfl

theorem subst_sources (s : Ren) (A B : Source) (Γ : Ctx) :
    substCtx s.lift (sources A B Γ) =
      sources (A.sub s.lift) (B.sub s.lift) (substCtx s Γ) := by
  rw [sources,subst_cons,subst_cons,subst_raise]; rfl

theorem subst_step (s : Ren) (X : SetExp Unit) (Γ : Ctx) :
    substCtx s.lift (stepCtx X Γ) = stepCtx (X.sub s) (substCtx s Γ) := by
  simp only [stepCtx, subst_cons, Slot.sub, Formula.kont_sub, Formula.sub,
    SetExp.bump_lift, subst_raise]
  rfl

def Code.sub (s : Ren) : Code → Code
  | .call p => .call (p.sub s)
  | .select is c => .select is (c.sub s)
  | .make Γ A B b c =>
      .make (substCtx s Γ) (A.sub s.lift) (B.sub s.lift) (b.sub s.lift) (c.sub s)
  | .declare D c => .declare (D.sub s.lift) (c.sub s.lift)
  | .pack t c => .pack (t.sub s.num) (c.sub s)
  | .unpack t => .unpack (t.sub s.num)
  | .induct Γ X t b f g =>
      .induct (substCtx s Γ) (X.sub s) (t.sub s.num) (b.sub s) (f.sub s.lift) (g.sub s)
  | .refl t c => .refl (t.sub s.num) (c.sub s)
  | .eqAx i args c => .eqAx i (args.map (Term.sub s.num)) (c.sub s)
  | .pred c => .pred (c.sub s)
  | .cast A c => .cast (A.sub s.lift) (c.sub s)
  | .impossible => .impossible

theorem Code.maxRow_sub (s : Ren) (c : Code) : (c.sub s).maxRow = c.maxRow := by
  induction c generalizing s <;>
    simp_all only [sub, maxRow, Formula.rank, Formula.rank_sub]

theorem Code.grade_sub (s : Ren) (c : Code) : (c.sub s).grade = c.grade := by
  induction c generalizing s <;> simp_all only [sub, grade]

end FiniteCopy
