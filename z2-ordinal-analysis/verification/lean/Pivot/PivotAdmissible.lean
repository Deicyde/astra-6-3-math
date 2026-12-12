import PivotSubst

/-! Two admissible rules: simultaneous substitution and structural selection. -/
namespace FiniteCopy
open Formula

variable {R : Arithmetic} {Γ Δ : Ctx} {c : Code}

theorem subst_base (s : Ren) (X : SetExp Unit) (Γ : Ctx) :
    substCtx s (baseCtx X Γ) = baseCtx (X.sub s) (substCtx s Γ) := by
  rw [baseCtx, subst_cons, Slot.sub, kont_sub]
  rfl

theorem Proves.sub (h : Proves R Γ c) (s : Ren) : Proves R (substCtx s Γ) (c.sub s) := by
  induction h generalizing s with
  | call p =>
    simp only [Code.sub, subst_cons, Slot.sub, Formula.sub, inst_sub]
    exact .call _
  | select is _ ih =>
    have u := ih s
    rw [subst_select] at u
    exact .select is u
  | make _ _ ih jh =>
    have u := ih s.lift
    rw [subst_sources] at u
    exact .make u (jh s)
  | declare _ ih =>
    have u := ih s.lift
    rw [subst_cons, subst_mark, subst_raise] at u
    exact .declare u
  | pack _ ih =>
    have u := ih s
    simp only [Code.sub, subst_cons, Slot.sub, Formula.sub, inst_sub, PairArg.num_sub] at u ⊢
    exact .pack u
  | unpack t =>
    simp only [Code.sub, subst_cons, Slot.sub, Formula.sub, kont_sub, inst_sub, PairArg.num_sub]
    exact .unpack _
  | @induct Γ X t b f g _ _ _ ih jh kh =>
    have u := ih s
    have v := jh s.lift
    rw [subst_base] at u
    rw [subst_step] at v
    exact .induct u v (kh s)
  | refl _ ih => exact .refl (ih s)
  | @eqAx Γ i args c _ ih =>
    rw [Code.sub]
    apply Proves.eqAx
    rw [Arithmetic.instance_sub]
    exact ih s
  | @pred Γ x y c _ ih =>
    exact .pred (x := x.sub s.num) (y := y.sub s.num) (ih s)
  | cast _ ih =>
    have u := ih s
    simp only [Code.sub, subst_cons, Slot.sub, Formula.sub, inst_sub, PairArg.num_sub] at u ⊢
    exact .cast u
  | impossible t => exact .impossible (t.sub s.num)

theorem Proves.raise (h : Proves R Γ c) :
    Proves R (raiseCtx Γ) (c.sub (Sub.wk Unit)) := by
  rw [← subst_wk]
  exact h.sub _

/-- The first matching slot is enough for a structural rule. An absent
slot can give the literal 0=0 only. -/
def locate (s : Slot Unit) : Ctx → Nat
  | [] => 0
  | u::xs => if s = u then 0 else locate s xs + 1

theorem locate_hit {s : Slot Unit} (g : s ∈ Γ ∨ s = .plain .truth) :
    Γ[locate s Γ]?.getD (.plain .truth) = s := by
  induction Γ with
  | nil =>
    rw [g.resolve_left List.not_mem_nil]
    rfl
  | cons u us ih =>
    rw [locate]
    split
    · next e => rw [e]; rfl
    next e =>
      apply ih
      exact g.imp_left (fun h => (List.mem_cons.mp h).resolve_left e)

def chooseSlots (Γ Δ : Ctx) := Δ.map (fun s => locate s Γ)

def Covers (Γ Δ : Ctx) := ∀ s ∈ Δ, s ∈ Γ ∨ s = .plain .truth

theorem Covers.refl (Γ : Ctx) : Covers Γ Γ := fun _ h => Or.inl h

theorem Covers.select (h : Covers Γ Δ) : selectCtx Γ (chooseSlots Γ Δ) = Δ := by
  induction Δ with
  | nil => rfl
  | cons u us ih =>
    change Γ[locate u Γ]?.getD (.plain .truth) :: selectCtx Γ (chooseSlots Γ us) = _
    rw [locate_hit (h _ List.mem_cons_self), ih (fun s su => h s (List.mem_cons_of_mem _ su))]

def Code.arrange (Γ Δ : Ctx) (c : Code) := Code.select (chooseSlots Γ Δ) c

theorem Proves.arrange (h : Proves R Δ c) (m : Covers Γ Δ) :
    Proves R Γ (c.arrange Γ Δ) := by
  apply Proves.select
  rw [m.select]
  exact h

theorem Code.arrange_max (Γ Δ : Ctx) (c : Code) : (c.arrange Γ Δ).maxRow = c.maxRow := rfl

end FiniteCopy
