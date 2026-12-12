import PivotDescent

/-! A closed computation has no challenge procedures in the table. This
extra invariant lets a reduction start directly from an empty end sequent
for any sound numerical signature. -/
namespace FiniteCopy

def Body.Pure : Body → Prop
  | .bind .. | .unary .. => True
  | .root | .oracle => False

def Cell.Pure : Cell → Prop
  | .closure d => d.Pure
  | _ => True

def Control.Pure : Control → Prop
  | .run .. | .send .. => True
  | _ => False

def Board.Pure (M : Board) := ∀ i, (M.cells i).Pure

def Effect.Pure (a : Effect) := (∀ i, (a.write i).Pure) ∧ a.control.Pure

theorem Cell.Pure.move {c : Cell} (h : c.Pure) (f : Nat → Nat) : (c.move f).Pure := by
  cases c with
  | closure b => cases b <;> exact h
  | _ => trivial

theorem Body.Pure.enter {b : Body} (h : b.Pure) (p : Param) (x y : Nat) :
    (b.enter p x y).Pure := by cases b <;> first | trivial | exact False.elim h

variable {T : Task} {M : Board} {z : Control} {b : Cell} {c : Code}
  {n x y f : Nat} {p : Param} {w : Nat → Cell} {A B : Ground}
  {E : Env} {xs : Refs} {Γ : Ctx}

theorem Board.Pure.allocate (h : M.Pure) (v : ∀ i, (w i).Pure) (p : z.Pure) :
    (Effect.allocate T M n w z).Pure := by
  refine ⟨?_,p⟩
  intro i
  change (M.fill T.colors n w i).Pure
  rw [Board.fill]
  split
  · exact h _
  dsimp only
  split
  · exact v _
  trivial

theorem Board.Pure.one (h : M.Pure) (v : b.Pure) (p : z.Pure) :
    (Effect.one T M b z).Pure :=
  h.allocate (fun _ => v) p

theorem Board.Pure.resume (h : M.Pure) : (Effect.resume T M E xs c).Pure :=
  h.allocate (fun _ => by trivial) (by trivial)

theorem Board.Pure.expose (h : M.Pure) : (Effect.expose M x y f).Pure := by
  refine ⟨?_,by trivial⟩
  intro i
  change (M.replica x i).Pure
  rw [Board.replica]
  split
  · exact h _
  exact (h _).move _

theorem Board.Pure.invoke (h : M.Pure)
    (a : Available T M M.last (.plain (.neg A B)) f) :
    (Effect.invoke T M f p x y).Pure := by
  obtain ⟨d,hit,_⟩ := a.get_closure
  have rd : M.fetch f = d := by rw [Board.fetch,hit]
  have clean := h f
  rw [hit,Cell.Pure] at clean
  refine ⟨h,?_⟩
  change ((M.fetch f).enter p x y).Pure
  rw [rd]
  exact clean.enter _ _ _

theorem Board.Pure.batch (h : M.Pure) (B : Batch) : (B.effect T M).Pure := by
  apply h.allocate
  · rintro (_|_) <;> trivial
  trivial

theorem Board.Pure.run (h : M.Pure) (v : Values T M M.last E Γ xs)
    (pr : Proves T.arith Γ c) : (c.execute T M E xs).Pure := by
  cases pr with
  | call p =>
    obtain ⟨f,l,rfl,callee,_⟩ := v.split
    rw [Slot.gr,Formula.gr_neg] at callee
    exact h.invoke callee
  | select | refl | eqAx | pred | cast => exact h.resume
  | make | declare | pack =>
    rw [Code.execute]
    exact h.one (by trivial) (by trivial)
  | unpack => exact h.expose
  | induct => exact h.batch _
  | impossible => exact h.allocate (fun _ => by trivial) (by trivial)

theorem Board.Pure.action (h : M.Pure) (p : z.Pure) (rd : Ready T M z) :
    (z.execute T M).Pure := by
  cases rd with
  | boot | ask | drive => exact False.elim p
  | run _ v pr _ => exact h.run v pr
  | send _ c _ _ => exact h.invoke c

theorem Control.Pure.now (h : z.Pure) : z.Now := by cases z <;> first | trivial | exact False.elim h

end FiniteCopy
