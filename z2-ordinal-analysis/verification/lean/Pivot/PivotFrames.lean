import PivotBridge

/-! Finite worlds are signed sequents. An extension substitutes terms
and set names in the old sequent, then adds hypotheses on either side. -/
namespace FiniteCopy
open Formula

abbrev unity : Ren := Sub.rename id
abbrev raiseOne : Ren := Sub.wk Unit
abbrev fresh : PairArg Unit := ⟨.var 0,.var 0⟩

def Signed.act (s : Ren) (a : Signed) : Signed := ⟨a.side,a.formula.sub s⟩
def Sequent.act (s : Ren) (Γ : Sequent) : Sequent := Γ.map (Signed.act s)

variable {Γ Δ Θ : Sequent} {s t : Ren} {A B : Source} {u v : Signed}

@[simp] theorem Formula.unity (A : Source) : A.sub FiniteCopy.unity = A := sub_id A
@[simp] theorem Signed.act_lhs (s : Ren) (A : Source) : (lhs A).act s = lhs (A.sub s) := rfl
@[simp] theorem Signed.act_rhs (s : Ren) (A : Source) : (rhs A).act s = rhs (A.sub s) := rfl

@[simp] theorem Signed.act_id (a : Signed) : a.act unity = a := by
  cases a; simp only [act,Formula.unity]

theorem Signed.act_twice (a : Signed) (s t : Ren) : (a.act s).act t = a.act (s.comp t) := by
  simp only [act,Formula.sub_sub]

theorem Signed.act_raise (a : Signed) (s : Ren) : a.up.act s.lift = (a.act s).up := by
  simp only [act,Signed.up,sub_up]

theorem Signed.act_put (a : Signed) (s : Ren) (p : PairArg Unit) :
    a.up.act (Sub.put p s) = a.act s := by
  simp only [act,Signed.up,up_put]

@[simp] theorem Sequent.act_id (Γ : Sequent) : Γ.act unity = Γ := by
  simp only [act,show Signed.act unity = id from funext Signed.act_id,List.map_id]

theorem Sequent.act_cons (s : Ren) (a : Signed) (Γ : Sequent) :
    act s (a::Γ) = a.act s :: act s Γ := rfl

theorem Sequent.act_twice (Γ : Sequent) (s t : Ren) : (Γ.act s).act t = Γ.act (s.comp t) := by
  simp only [act,List.map_map,Function.comp_def,Signed.act_twice]

theorem Sequent.lift_act (Γ : Sequent) (s : Ren) : Γ.lift.act s.lift = (Γ.act s).lift := by
  simp only [act,lift,List.map_map,Function.comp_def,Signed.act_raise]

theorem Sequent.lift_put (Γ : Sequent) (s : Ren) (p : PairArg Unit) :
    Γ.lift.act (Sub.put p s) = Γ.act s := by
  simp only [act,lift,List.map_map,Function.comp_def,Signed.act_put]

theorem Sequent.lift_eq (Γ : Sequent) : Γ.lift = Γ.act raiseOne := rfl

def Slice (Γ Δ : Sequent) (s : Ren) := ∀ u ∈ Γ, u.act s ∈ Δ

theorem Slice.refl (Γ : Sequent) : Slice Γ Γ unity := fun u h => by rwa [Signed.act_id]

theorem Slice.trans (p : Slice Γ Δ s) (q : Slice Δ Θ t) : Slice Γ Θ (s.comp t) :=
  fun u h => by rw [←Signed.act_twice]; exact q _ (p _ h)

theorem Slice.add (p : Slice Γ Δ s) (a : Signed) : Slice Γ (a::Δ) s :=
  fun _ h => List.mem_cons_of_mem _ (p _ h)

theorem Slice.entry (p : Slice Γ Δ s) (a : Signed) : Slice (a::Γ) (a.act s::Δ) s := by
  intro v h
  rcases List.mem_cons.mp h with rfl|h
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (p _ h)

theorem Slice.under (Γ : Sequent) : Slice Γ Γ.lift raiseOne :=
  fun _ h => List.mem_map_of_mem h

theorem Slice.act (Γ : Sequent) (s : Ren) : Slice Γ (Γ.act s) s :=
  fun _ h => List.mem_map_of_mem h

theorem Slice.project (p : Slice Γ Δ s) : Γ.act s ⊆ Δ := by
  intro u h
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
  exact p a m

theorem Sub.identity_right (s : Ren) : s.comp unity = s := by
  refine ext (fun _ => rfl) (fun _ => Term.sub_id _) ?_
  intro i
  change (s.set i).sub unity = s.set i
  cases s.set i <;> rfl

theorem Sub.identity_left (s : Ren) : unity.comp s = s := by
  exact ext (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem Sub.eta : put fresh raiseOne = unity := by
  apply ext
  · intro;rfl
  all_goals intro i; cases i <;> rfl

theorem Formula.fresh_inst (A : Source) : (A.sub raiseOne.lift).inst fresh = A := by
  rw [inst,sub_sub,Sub.lift_single,Sub.eta,Formula.unity]

theorem Formula.under_inst (A : Source) (s : Ren) (p : PairArg Unit) :
    (A.sub s.lift).inst p = A.sub (Sub.put p s) := by
  rw [inst,sub_sub,Sub.lift_single]

theorem Sub.under_comp (s t : Ren) (p : PairArg Unit) :
    (Sub.put p s).comp t = Sub.put (p.sub t) (s.comp t) := by
  apply ext
  · intro;rfl
  all_goals intro i; cases i <;> rfl

theorem Formula.twin (A : Source) (s t : Ren) (p : PairArg Unit) :
    (A.sub (Sub.put p s)).sub t = A.sub (Sub.put (p.sub t) (s.comp t)) := by
  rw [sub_sub,Sub.under_comp]

namespace Comprehension

theorem raised_sub (D : Source) (s : Ren) :
    (raised D).sub s.lift.lift = raised (D.sub s.lift) := by
  rw [raised,sub_sub,Sub.lift_comp,Sub.wk_lift,raised,sub_sub,Sub.lift_comp]

theorem instance_sub (D : Source) (s : Ren) :
    (instanceAt D).sub s.lift.lift = instanceAt (D.sub s.lift) := by
  rw [instanceAt,inst_sub,raised_sub,raised_sub]
  rfl

theorem forward_sub (D : Source) (s : Ren) :
    (forward D).sub s.lift = forward (D.sub s.lift) := by
  rw [forward,sub,kont_sub,instance_sub]
  rfl

theorem backward_sub (D : Source) (s : Ren) :
    (backward D).sub s.lift = backward (D.sub s.lift) := by
  rw [backward,sub,instance_sub]
  rfl

end Comprehension
end FiniteCopy
