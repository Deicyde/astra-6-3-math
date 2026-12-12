import PivotGround

/-! Moving declaration names while retaining numerical data and all
uninstantiated binders. -/
namespace FiniteCopy

variable {α β : Type}

def Sub.Renaming (s : Sub α β) : Prop := ∀ i, ∃ j, s.num i = .var j

theorem Sub.Renaming.lift {s : Sub α β} (e : s.Renaming) : s.lift.Renaming := by
  rintro (_|i)
  · exact ⟨0,rfl⟩
  obtain ⟨j,h⟩ := e i
  exact ⟨j+1, congrArg Term.bump h⟩

theorem Term.norm_rename (t : Term) (L : Language) {s : Sub α β} (e : s.Renaming) :
    (t.sub s.num).norm L = (t.norm L).sub s.num := by
  have step (k : Nat) (u v : Term) :
      form L k (u.sub s.num) (v.sub s.num) = (form L k u v).sub s.num := by
    cases u <;> cases v <;> simp only [form, sub] <;>
      first | rfl | (obtain ⟨_,h⟩ := e _; rw [h])
  induction t with
  | lit => rfl
  | var i =>
    obtain ⟨j,r⟩ := e i
    simp only [norm, sub, r]
  | app k u v iu iv => rw [sub, norm, iu, iv, step, norm]

theorem Formula.norm_rename (A : Formula α) (L : Language) {s : Sub α β} (e : s.Renaming) :
    (A.sub s).norm L = (A.norm L).sub s := by
  induction A generalizing s with
  | eqn | mem => simp only [sub, norm, Term.norm_rename _ _ e]
  | neg A B ih jh => simp only [sub, norm, ih e.lift, jh e.lift]

theorem Formula.gr_kont (A : Source) (L : Language) (E : Env) :
    A.kont.gr L E = (A.gr L E).kont := by
  rw [gr, kont_sub, kont, norm, up,
    norm_rename _ _ (show (Sub.wk Name).Renaming from fun i => ⟨i+1,rfl⟩)]
  rfl

theorem Formula.gr_norm (A : Source) (L : Language) (E : Env) :
    (A.gr L E).norm L = A.gr L E := by
  have h := norm_after (A.sub E.values) L (Sub.rename id)
  rwa [sub_id, sub_id] at h

theorem Formula.up_at (A : Ground) (L : Language) (p : Param) :
    A.up.atArg L p = A.norm L := by rw [atArg, up_inst]

def Name.move (f : Nat → Nat) : Name → Name
  | .ext => .ext
  | .decl n => .decl (f n)

def Param.move (f : Nat → Nat) (p : Param) : Param :=
  ⟨p.num, p.set.move f⟩

def Env.move (f : Nat → Nat) (E : Env) : Env := E.map (Param.move f)

def formMove (f : Nat → Nat) : Sub Name Name := .rename (Name.move f)

def Formula.move (A : Ground) (f : Nat → Nat) : Ground := A.sub (formMove f)

theorem Env.move_lookup (E : Env) (f : Nat → Nat) (n : Nat) :
    (E.move f).lookup n = (E.lookup n).move f := by
  unfold lookup move
  rw [List.getElem?_map]
  cases E[n]? <;> rfl

theorem Env.values_move (E : Env) (f : Nat → Nat) :
    E.values.comp (formMove f) = (E.move f).values := by
  apply Sub.ext
  · intro; rfl
  · intro i
    change Term.lit (E.lookup i).num = Term.lit ((E.move f).lookup i).num
    rw [move_lookup]
    rfl
  intro i
  change SetExp.const ((E.lookup i).set.move f) = SetExp.const ((E.move f).lookup i).set
  rw [move_lookup]
  rfl

theorem Formula.move_rank (A : Ground) (f : Nat → Nat) : (A.move f).rank = A.rank :=
  rank_sub _ _

theorem Formula.gr_move (A : Source) (L : Language) (E : Env) (f : Nat → Nat) :
    A.gr L (E.move f) = (A.gr L E).move f := by
  rw [gr, gr, move, ← Env.values_move, ← sub_sub,
    norm_rename _ _ (show (formMove f).Renaming from fun i => ⟨i,rfl⟩)]

theorem Formula.family_move (A : Source) (L : Language) (E : Env) (f : Nat → Nat) :
    A.family L (E.move f) = (A.family L E).move f := by
  have lift : (formMove f).lift = formMove f := Sub.rename_lift _
  rw [family, family, move, ← Env.values_move, ← Sub.lift_comp, lift, ← sub_sub,
    norm_rename _ _ (show (formMove f).Renaming from fun i => ⟨i,rfl⟩)]

theorem Formula.at_move (A : Ground) (L : Language) (p : Param) (f : Nat → Nat) :
    (A.move f).atArg L (p.move f) = (A.atArg L p).move f := by
  have lift : (formMove f).lift = formMove f := Sub.rename_lift _
  have heq : (formMove f).comp (Sub.single (p.move f).term) = (Sub.single p.term).comp (formMove f) := by
    rw [Sub.single_comp]
    have h := Sub.lift_single (formMove f) (p.move f).term
    rw [lift] at h
    exact h
  rw [atArg, atArg, move, move, inst, inst, sub_sub, heq, ← sub_sub,
    norm_rename _ _ (show (formMove f).Renaming from fun i => ⟨i,rfl⟩)]

theorem Formula.neg_move (A B : Ground) (f : Nat → Nat) :
    (neg A B).move f = .neg (A.move f) (B.move f) := by
  unfold move formMove
  rw [sub, Sub.rename_lift]

theorem Formula.kont_move (A : Ground) (f : Nat → Nat) :
    A.kont.move f = (A.move f).kont := kont_sub _ _

/-- Only declarations earlier than the current position can occur in a saved environment. -/
def Name.Before (y : Nat) : Name → Prop
  | .ext => True
  | .decl x => x < y

def Env.Before (E : Env) (y : Nat) : Prop :=
  ∀ p, p ∈ E → p.set.Before y

theorem Env.Before.lookup {E : Env} {y : Nat} (e : E.Before y) (i : Nat) :
    (E.lookup i).set.Before y := by
  unfold Env.lookup
  cases h : E[i]? with
  | none => trivial
  | some p => exact e p (List.mem_of_getElem? h)

theorem Env.Before.push {E : Env} {y : Nat} {p : Param}
    (e : E.Before y) (h : p.set.Before y) : Env.Before (p :: E) y := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl|l
  · exact h
  exact e _ l

theorem Env.Before.move {E : Env} {y z : Nat} (e : E.Before y)
    {f : Nat → Nat} (h : ∀ x, x < y → f x < z) : (E.move f).Before z := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  have b := e p hp
  cases p with
  | mk n a =>
    cases a with
    | ext => trivial
    | decl x => exact h x b

theorem Env.Before.later {E : Env} {y z : Nat} (e : E.Before y)
    (h : y ≤ z) : E.Before z := by
  intro p hp
  have b := e p hp
  cases p with
  | mk n a =>
    cases a with
    | ext => trivial
    | decl x => exact Nat.lt_of_lt_of_le b h

theorem Env.Before.fixed {E : Env} {y : Nat} (e : E.Before y)
    {f : Nat → Nat} (h : ∀ x, x < y → f x = x) : E.move f = E := by
  unfold Env.move
  apply List.map_congr_left (g := id) ?_ |>.trans (List.map_id _)
  intro p hp
  have b := e p hp
  cases p with
  | mk n a =>
    cases a with
    | ext => rfl
    | decl x => exact congrArg (fun u => Param.mk n (.decl u)) (h x b)

end FiniteCopy
