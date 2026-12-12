import PivotReal

/-! At a world Γ, a set X tabulates D over the number variable when
reading X and evaluating D are interconvertible in every extension.
Provides is the continuation form of the existence of such a table. -/
namespace FiniteCopy
open Formula Comprehension

def valueOf (D : Source) (s : Ren) (x : Term) := D.sub (Sub.put (.numberOnly x) s)

def Table (R : Arithmetic) (k : Nat) (Γ : Sequent) (X : SetExp Unit) (D : Source) (s : Ren) :=
  ∀ Δ t, Slice Γ Δ t → ∀ x, Matches R k Δ (mem x (X.sub t)) (valueOf D (s.comp t) x)

def Provides (R : Arithmetic) (k : Nat) (D : Source) :=
  ∀ (Γ : Sequent) (s : Ren),
    (∀ Δ t, Slice Γ Δ t → ∀ X, Table R k Δ X D (s.comp t) → Low R k Δ) → Low R k Γ

def addSet (X : SetExp Unit) (s : Ren) : Ren := Sub.put ⟨.var 0,X⟩ s

variable {R : Arithmetic} {k : Nat} {Γ Δ Θ Ξ : Sequent} {s t u : Ren}
  {A B C D : Source} {p : PairArg Unit} {X : SetExp Unit}

theorem valueOf_sub (D : Source) (s t : Ren) (x : Term) :
    (valueOf D s x).sub t = valueOf D (s.comp t) (x.sub t.num) := by
  rw [valueOf,twin,PairArg.num_sub,valueOf]

def Table.move (a : Table R k Γ X D s) (w : Slice Γ Δ t) :
    Table R k Δ (X.sub t) D (s.comp t) := by
  intro Θ u z x
  rw [SetExp.sub_sub,Sub.assoc]
  exact a _ _ (w.trans z) _

theorem formula_in_table (D : Source) (s t : Ren) (X : SetExp Unit) (p : PairArg Unit) :
    ((instanceAt D).sub (addSet X s).lift).sub (Sub.put p t) =
      valueOf D (s.comp t) p.number := by
  rw [pass,instanceAt,inst_sub,PairArg.num_sub,raised,raised,sub_sub,sub_sub,
    Sub.lift_comp,Sub.lift_comp,Sub.wk_put,←Sub.assoc,addSet,Sub.wk_put,under_inst]
  rfl

theorem member_in_table (s t : Ren) (X : SetExp Unit) (p : PairArg Unit) :
    (member.sub (addSet X s).lift).sub (Sub.put p t) =
      mem p.number (X.sub t) := by
  rw [pass]
  rfl

def Table.fromLaws (a : Force R k Γ ((forward D).sub (addSet X s)))
    (b : Force R k Γ ((backward D).sub (addSet X s))) :
    Table R k Γ X D s := by
  rw [forward,sub,kont_sub] at a
  rw [backward,sub,kont_sub] at b
  intro Δ t m x
  have f := a.applyAt m (.numberOnly x)
  have g := b.applyAt m (.numberOnly x)
  rw [member_in_table,formula_in_table] at f g
  exact ⟨f,g⟩

def Table.forward (w : Table R k Γ X D s) :
    Force R k Γ ((Comprehension.forward D).sub (addSet X s)) := by
  rw [Comprehension.forward,sub,kont_sub]
  apply Force.imply
  intro Δ t m p a
  rw [member_in_table] at a
  rw [formula_in_table]
  exact (w _ _ m _).toRight a

def Table.backward (w : Table R k Γ X D s) :
    Force R k Γ ((Comprehension.backward D).sub (addSet X s)) := by
  rw [Comprehension.backward,sub,kont_sub]
  apply Force.imply
  intro Δ t m p a
  rw [formula_in_table] at a
  rw [member_in_table]
  exact (w _ _ m _).toLeft a

def Provides.comp (d : Provides R k D) (p : Resolves R k (SQ.comp Ξ D)) :
    Resolves R k Ξ := by
  intro Γ s v
  apply d _ s
  intro Δ t w X a
  exact p _ _ (((v.bind w ⟨.var 0,X⟩).left a.backward).left a.forward)

theorem addSet_lift (s : Ren) : addSet (.var 0) (s.comp raiseOne) = s.lift := by
  refine Sub.ext (fun _ => rfl) ?_ ?_
  · rintro (_|i) <;> rfl
  rintro (_|i)
  · rfl
  change (s.set i).sub raiseOne = (s.set i).bump
  cases s.set i <;> rfl

def Provides.small (b : D.rank+1 ≤ k) : Provides R k D := by
  intro Γ s c
  let E := D.sub s.lift
  let a := lhs (forward E)
  let d := lhs (backward E)
  have m : E.rank = D.rank := rank_sub _ _
  apply Low.comp (D := E) (by rwa [m]) trivial
  apply c _ _ (((Slice.under Γ).add d).add a) (.var 0)
  apply Table.fromLaws
  · rw [addSet_lift,forward_sub]
    exact (reflectSmall R k (forward E) (by rw [forward_rank,m];change _ ≤ k+2;omega)).left List.mem_cons_self
  rw [addSet_lift,backward_sub]
  exact (reflectSmall R k (backward E)
    (by rw [backward_rank,m];change _ ≤ k+2;omega)).left (List.mem_cons_of_mem _ List.mem_cons_self)

end FiniteCopy
