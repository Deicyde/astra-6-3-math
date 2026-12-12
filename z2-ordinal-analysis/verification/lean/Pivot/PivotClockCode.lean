import PivotNumeric

/-! Primitive recursiveness of the numerical evaluator. The input height
is a variable in these results. -/
namespace FiniteCopy
open Graph Numeric

variable {X Y : Type} {V : Inputs X} {W : Inputs Y} {G : X → Graph}
  {f : Nat → Nat} {x y j h i t q : X → Nat}

theorem Presented.subst (u : Presented f V G) (s : Y → X) (p : MapVars f V W s) :
    Presented f W (fun z => G (s z)) :=
  ⟨u.last.subst s p,fun {_ _} r w {_ _ _} j a b => u.edge (fun z => s (r z))
    (fun v l => (p v l).subst r w) j a b⟩

theorem Presented.up (u : Presented f V G) : Presented f (more V) (fun z => G z.1) :=
  u.subst Prod.fst (add_vars f V)

theorem Presented.near (u : Presented f V G) (r : Built f V j) :
    Built f V (fun z => Numeric.near (G z) (j z)) :=
  u.last.scan (fun z k => (G z).Edge (j z) k (G z).last)
    (u.edge _ (add_vars f V) r.up Built.index.succ u.last.up)

theorem Presented.row (u : Presented f V G) (p : Built f V h) :
    Built f V (fun z => Numeric.row (G z) (h z)) :=
  p.scan (fun z k => (G z).Edge k (Numeric.near (G z) k) (G z).last)
    (u.edge _ (add_vars f V) Built.index.succ (u.up.near Built.index.succ) u.last.up)

theorem Presented.change (u : Presented f V G) (l : Built f V h) (r : Built f V i) :
    Built f V (fun z => Numeric.pack (h z) (Numeric.change (G z) (h z) (i z))) := by
  have test : Checks f V (fun z => expandible (G z) (i z)) :=
    (Built.zero.lt r).and (u.edge id (fun _ v => Built.var v)
      (.const 1) (u.near (.const 1)) u.last)
  have row' := u.row l
  have a := u.near row'
  have yes := u.copy a row' (u.last.add ((u.last.sub a).mul r)).pred
  have no := u.truncate u.last.pred (fun _ => Nat.sub_le _ _)
  apply (test.branch (yes.pack l) (no.pack l)).congr
  intro z
  unfold Numeric.change
  split <;> rfl

theorem Built.step (l : Built f V h) (p : Built f V q) (r : Built f V i) :
    Built f V (fun z => Numeric.step (h z) (q z) (i z)) :=
  ((p.eq .zero).or (p.lastAt.eq .zero)).branch .zero ((Presented.read l p).change l r)

theorem Built.run (l : Built f V h) (a : Built f V x) (d : Built f V t) :
    Built f V (fun z => Numeric.run (h z) (x z) (t z)) := by
  have s := (Presented.clique l (Built.const 1)).pack l
  apply (Built.loop s (l.up.step Built.prev (a.up.add Built.index)) d).congr
  intro z
  induction t z with
  | zero => rfl
  | succ n ih =>
    rw [foldNum,Numeric.run]
    exact congrArg (fun v => Numeric.step (h z) v (x z + n)) ih

theorem Built.emptyAt (l : Built f V h) (a : Built f V x) (d : Built f V t) :
    Checks f V (fun z => EmptyAt (h z) (x z) (t z)) :=
  ⟨_,l.run a d,fun _ => (Numeric.empty_iff _ _ _).symm⟩

end FiniteCopy
