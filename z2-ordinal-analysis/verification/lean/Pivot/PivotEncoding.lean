import PivotBits

/-! Closure of graph coding and copying under primitive recursion. -/
namespace FiniteCopy
open Graph Numeric

variable {X Y : Type} {V : Inputs X} {W : Inputs Y} {G : X → Graph}
  {f : Nat → Nat} {x y j h w a b r t q : X → Nat}

def MapVars (f : Nat → Nat) (V : Inputs X) (W : Inputs Y) (s : Y → X) :=
  ∀ v, V v → Built f W (fun z => v (s z))

theorem add_vars (f : Nat → Nat) (V : Inputs X) :
    MapVars f V (more V) Prod.fst := fun _ p => (Built.var p).up

structure Presented (f : Nat → Nat) (V : Inputs X) (G : X → Graph) : Prop where
  last : Built f V (fun z => (G z).last)
  edge : ∀ {Y : Type} {W : Inputs Y} (s : Y → X), MapVars f V W s →
    ∀ {j x y}, Built f W j → Built f W x → Built f W y →
        Checks f W (fun z => (G (s z)).Edge (j z) (x z) (y z))

theorem Built.volume (l : Built f V h) (p : Built f V w) :
    Built f V (fun z => Numeric.volume (h z) (w z)) :=
  p.mul (p.mul l.succ)

theorem Built.address (p : Built f V w) (l : Built f V j) (d : Built f V x) (e : Built f V y) :
    Built f V (fun z => Numeric.address (w z) (j z) (x z) (y z)) :=
  d.add (p.mul (e.add (p.mul l)))

theorem Built.lastAt (p : Built f V q) : Built f V (fun z => Numeric.lastAt (q z)) :=
  p.pred.left

theorem Presented.read (l : Built f V h) (p : Built f V q) :
    Presented f V (fun z => Numeric.read (h z) (q z)) := by
  refine ⟨p.lastAt,?_⟩
  intro Y W s w j x y c i d
  have h' := l.subst s w
  have q' := p.subst s w
  have n := q'.lastAt.succ
  have a := (c.le h').and (q'.pred.right.bit (h'.volume n) (n.address c i d))
  exact ((i.lt d).and ((d.le q'.lastAt).and a)).congr
    (fun z => (read_edge _ _ _ _ _).symm)

theorem Presented.clique (l : Built f V h) (p : Built f V b) :
    Presented f V (fun z => Graph.clique (h z) (b z)) := by
  refine ⟨p,?_⟩
  intro Y W s w j x y c i d
  exact ((i.lt d).and ((d.le (p.subst s w)).and (c.le (l.subst s w)))).congr
    (fun _ => clique_edge.symm)

theorem Presented.pack (l : Built f V h) (u : Presented f V G) :
    Built f V (fun z => Numeric.pack (h z) (G z)) := by
  have w := u.last.succ
  have d := (Built.index (f := f) (V := V)).div w.up
  have c := u.edge _ (add_vars f V) (d.div w.up) (Built.index.mod w.up) (d.mod w.up)
  exact (u.last.pair ((l.volume w).bits (fun z => atSlot (G z)) c)).succ

theorem Presented.truncate (u : Presented f V G) (n : Built f V t)
    (l : ∀ z, t z ≤ (G z).last) :
    Presented f V (fun z => (G z).truncate (t z)) := by
  refine ⟨n,?_⟩
  intro Y W s w j x y c i d
  apply ((d.le (n.subst s w)).and (u.edge _ w c i d)).congr
  intro z
  have p := truncate_initial _ (l (s z))
  exact ⟨fun q => (p.agree _ _ _ q.1).mpr q.2,
    fun q => ⟨q.le_last,(p.agree _ _ _ q.le_last).mp q⟩⟩

theorem Built.block (u : Built f V a) (v : Built f V b) (p : Built f V x) :
    Built f V (fun z => Graph.block (a z) (b z) (x z)) :=
  (p.sub u).div (v.sub u)

theorem Built.old (u : Built f V a) (v : Built f V b) (p : Built f V x) :
    Built f V (fun z => Graph.old (a z) (b z) (x z)) :=
  (p.lt u).branch p (u.add ((p.sub u).mod (v.sub u)))

theorem Built.localTest (u : Built f V a) (v : Built f V b) (p : Built f V x) (q : Built f V y) :
    Checks f V (fun z => Graph.Local (a z) (b z) (x z) (y z)) :=
  (p.lt u).or ((u.block v p).eq (u.block v q))

theorem Presented.copy (u : Presented f V G) (d : Built f V a) (e : Built f V r) (n : Built f V t) :
    Presented f V (fun z => (G z).copy (a z) (r z) (t z)) := by
  refine ⟨n,?_⟩
  intro Y W s w j x y c i k
  have a' := d.subst s w
  have b' := u.last.subst s w
  have r' := e.subst s w
  have t' := n.subst s w
  have X' := a'.old b' i
  have Y' := a'.old b' k
  have yes := u.edge _ w c X' Y'
  have over := (Y'.eq a').or (u.edge _ w c a' Y')
  have other := (c.lt r').and ((u.edge _ w c X' b').and over)
  have test := (a'.localTest b' i k).ite yes other
  apply ((i.lt k).and ((k.le t').and test)).congr
  intro z
  split
  · exact (copy_local (by assumption)).symm
  exact (copy_cross (by assumption)).symm

end FiniteCopy
