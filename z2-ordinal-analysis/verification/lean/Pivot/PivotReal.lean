import PivotOrdinary

/-! Truth and falsity of negative formulas in the normalization
construction. A table equivalence is used in both directions. -/
namespace FiniteCopy
open Formula

structure SameData (U V : Type) where
  toRight : U → V
  toLeft : V → U

def SameData.symm {U V : Type} (p : SameData U V) : SameData V U :=
  ⟨p.toLeft,p.toRight⟩

def SameData.trans {U V W : Type} (p : SameData U V) (q : SameData V W) : SameData U W :=
  ⟨q.toRight ∘ p.toRight,p.toLeft ∘ q.toLeft⟩

def SameData.refl (U : Type) : SameData U U := ⟨id,id⟩

def Matches (R : Arithmetic) (k : Nat) (Γ : Sequent) (A B : Source) :=
  SameData (Force R k Γ A) (Force R k Γ B)

variable {R : Arithmetic} {k : Nat} {Γ Δ : Sequent} {s t u : Ren}
  {A B C D : Source} {p : PairArg Unit}

theorem Sub.assoc (s t u : Ren) : (s.comp t).comp u = s.comp (t.comp u) := by
  refine ext (fun _ => rfl) ?_ ?_
  · exact fun _ => Term.sub_sub _ _ _
  exact fun _ => SetExp.sub_sub _ _ _

theorem Sub.in_out (p : PairArg Unit) (s : Ren) : s.lift.comp (Sub.put p unity) = Sub.put p s := by
  rw [Sub.lift_put,Sub.identity_right]

def Force.trueAt : Force R k Γ truth := Force.fromAtom rfl (Low.refl _)

def Deny.kont (z : Deny R k Γ A) : Force R k Γ A.kont := by
  apply Force.make
  intro Δ s w u a _
  rw [up_put] at a
  exact z _ _ w a

def Force.deny (z : Force R k Γ A.kont) : Deny R k Γ A := by
  intro Δ s w a
  apply z.use w .dummy
  · rw [up_put];exact a
  exact Force.trueAt

def Force.imply (v : ∀ Δ t, Slice Γ Δ t → ∀ p,
    Force R k Δ (A.sub (Sub.put p t)) → Force R k Δ (B.sub (Sub.put p t))) :
    Force R k Γ (neg A B.kont) := by
  apply Force.make
  intro Δ s w p a b
  rw [kont_sub] at b
  exact (v _ _ w _ a).absurd b.deny

def Force.applyAt (v : Force R k Γ (neg A B.kont)) (w : Slice Γ Δ s)
    (p : PairArg Unit) (x : Force R k Δ (A.sub (Sub.put p s))) :
    Force R k Δ (B.sub (Sub.put p s)) := by
  apply Again.stable
  intro Θ t m y
  refine v.use (w.trans m) (p.sub t) ?_ ?_
  · have a := x.move m
    rw [Formula.twin] at a
    exact a
  rw [Formula.twin] at y
  rw [kont_sub]
  exact y.kont

def Matches.pair (lx : ∀ Δ s, Slice Γ Δ s → ∀ p,
    Matches R k Δ (A.sub (Sub.put p s)) (B.sub (Sub.put p s)))
    (ly : ∀ Δ s, Slice Γ Δ s → ∀ p,
    Matches R k Δ (C.sub (Sub.put p s)) (D.sub (Sub.put p s))) :
    Matches R k Γ (A.neg C) (B.neg D) :=
  ⟨fun q => Force.make (fun _ _ w p x y =>
    q.use w p ((lx _ _ w p).toLeft x) ((ly _ _ w p).toLeft y)),
   fun q => Force.make (fun _ _ w p x y =>
    q.use w p ((lx _ _ w p).toRight x) ((ly _ _ w p).toRight y))⟩

end FiniteCopy
