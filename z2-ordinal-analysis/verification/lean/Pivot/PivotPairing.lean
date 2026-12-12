import PivotOccurs

/-! Convert a family on two numerical arguments to a family on one.
Only the two projection equations are needed in the object calculus. -/
namespace FiniteCopy
open Formula Coordinates

variable {R : Arithmetic} {k : Nat} {Γ Δ : Sequent} {s t : Ren}
  {x y : Term} {A : Source}

def Coordinates.projectLeft (l : Laws R) (n i : Term) :
    Force R k Γ (eqn (fst (both n i)) n) := by
  apply Force.fromAtom rfl
  have d := Low.defn (R := R) (k := k) (Γ := Γ) 5 [n,i]
  rw [SQ.equation,Arithmetic.instancePair,l.fst] at d
  exact d

def Coordinates.projectRight (l : Laws R) (n i : Term) :
    Force R k Γ (eqn (snd (both n i)) i) := by
  apply Force.fromAtom rfl
  have d := Low.defn (R := R) (k := k) (Γ := Γ) 6 [n,i]
  rw [SQ.equation,Arithmetic.instancePair,l.snd] at d
  exact d

def Matches.equality (A : Source) (e : Force R k Γ (eqn x y)) :
    Matches R k Γ (A.inst (.numberOnly x)) (A.inst (.numberOnly y)) :=
  ⟨Force.rewrite A e,
   Force.rewrite A (Force.fromAtom rfl (e.atom rfl).symmetric)⟩

def Matches.value (A : Source) (s : Ren) (e : Force R k Γ (eqn x y)) :
    Matches R k Γ (valueOf A s x) (valueOf A s y) := by
  rw [valueOf,valueOf,←under_inst,←under_inst]
  exact Matches.equality _ e

abbrev two (D : Source) (s : Ren) (n i : Term) :=
  valueOf D (Sub.put (.numberOnly n) s) i

theorem Formula.atSecond (A : Source) (s : Ren) (n i : Term) :
    (A.sub (Sub.put (.numberOnly i.bump) s.lift)).inst (.numberOnly n) =
      two A s n i := by
  rw [inst,sub_sub,Sub.under_comp,Sub.lift_single,PairArg.num_sub,Term.bump_at]
  rfl

def Matches.first (A : Source) (s : Ren) (i : Term) (e : Force R k Γ (eqn x y)) :
    Matches R k Γ (two A s x i) (two A s y i) := by
  rw [←atSecond,←atSecond]
  exact Matches.equality _ e

def Coordinates.curry (A : Source) : Source :=
  A.sub (Sub.put (.numberOnly (snd (.var 0))) (Sub.put (.numberOnly (fst (.var 0))) raiseOne))

theorem Coordinates.read (A : Source) (s : Ren) (w : Term) :
    valueOf (curry A) s w = two A s (fst w) (snd w) := by
  rw [valueOf,curry,sub_sub,Sub.under_comp,Sub.under_comp,Sub.wk_put]
  rfl

def Coordinates.combine (l : Laws R) (A : Source) (s : Ren) (n i : Term) :
    Matches R k Γ (valueOf (curry A) s (both n i)) (two A s n i) := by
  rw [read]
  exact SameData.trans (Matches.value _ _ (projectRight l n i))
    (Matches.first _ _ _ (projectLeft l n i))

def Coordinates.uncurry (l : Laws R) (A : Source) (s t : Ren) (n : Term) (p : PairArg Unit)
    (h : A.uses 0 = false) :
    Matches R k Γ (valueOf (curry A) (s.comp t) (both (n.sub t.num) p.number))
      ((A.sub (Sub.put (.numberOnly n) s).lift).sub (Sub.put p t)) := by
  rw [pass,Sub.under_comp,PairArg.num_sub,A.ignore _ _ h]
  exact combine l _ _ _ _

end FiniteCopy
