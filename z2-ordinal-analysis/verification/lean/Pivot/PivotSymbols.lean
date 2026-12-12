import PivotVocabulary

/-! The extension has a joint primitive recursive interpreter whenever
the original language does. -/
namespace FiniteCopy
open Expand

variable {X : Type} {V : Inputs X} {f : Nat → Nat}
  {i x y : X → Nat} {R : Arithmetic} {L : Language}

theorem Built.record (a : Built f V x) (b : Built f V y) :
    Built f V (fun z => Expand.record (x z) (y z)) := (a.pair b).succ

theorem Built.next (a : Built f V x) (b : Built f V y) :
    Built f V (fun z => Expand.next (x z) (y z)) :=
  a.choose0 (b.record .zero) (a.pred.left.record a.pred.right.succ)

theorem Built.test (p : L.Primitive) (a : Nat) (b : Built f V y) (x : X → Nat) :
    Built f V (fun z => Expand.test L a (x z) (y z)) :=
  b.pred.right.choose0 (.const 1)
    (p.eval (.const (a+5)) b.pred.left b.pred.right.pred)

theorem Built.parts (i : X → Nat) (F : Nat → X → Nat) (a : Built f V i)
    (z : Built f V (F 0)) (s : ∀ j : X → Nat, Built f V j →
      Built f V (fun t => F (j t + 1) t)) : Built f V (fun t => F (i t) t) := by
  apply (a.choose0 z (s _ a.pred)).congr
  intro t
  split
  · next h => rw [h]
  next h => rw [show i t-1+1=i t by omega]

theorem Language.primitives (l : Language)
    (append : PR2 Nat.succ l.append) (test : PR2 Nat.succ l.test)
    (ops : Built Nat.succ (more original) (fun z => l.aux z.1 z.2.1 z.2.2)) :
    l.Primitive := by
  let V := more original
  have a : Built Nat.succ V (fun z => z.2.1) := Built.index
  have b : Built Nat.succ V (fun z => z.2.2) := Built.prev
  have c : Built Nat.succ V (fun z => z.1) := (PR.input Nat.succ).up
  refine Built.parts (X := Nat × Nat × Nat) _ (fun i z => l.eval i z.2.1 z.2.2) c a.succ ?_
  intro i p
  refine Built.parts (X := Nat × Nat × Nat) _ (fun j z => l.eval (j+1) z.2.1 z.2.2) p (a.add b) ?_
  intro j q
  refine Built.parts (X := Nat × Nat × Nat) _ (fun k z => l.eval (k+2) z.2.1 z.2.2) q (a.mul b) ?_
  intro k r
  refine Built.parts (X := Nat × Nat × Nat) _ (fun m z => l.eval (m+3) z.2.1 z.2.2) r (append.apply a b) ?_
  intro m s
  refine Built.parts (X := Nat × Nat × Nat) _ (fun n z => l.eval (n+4) z.2.1 z.2.2) s (test.apply a b) ?_
  intro n t
  apply ops.subst (fun z => (n z,z.2))
  rintro v (rfl|rfl|⟨u,h,rfl⟩)
  · exact a
  · exact b
  change u = id at h
  subst u
  exact t

theorem Expand.primitive (p : L.Primitive) (a : Nat) : (language L a).Primitive := by
  let V := more original
  have x : Built Nat.succ V (fun z => z.2.1) := Built.index
  have y : Built Nat.succ V (fun z => z.2.2) := Built.prev
  have c : Built Nat.succ V (fun z => z.1) := (PR.input Nat.succ).up
  refine Language.primitives _ (x.next y) (Built.test p a y (fun z => z.2.1)) ?_
  refine Built.parts (X := Nat × Nat × Nat) _ (fun i z => ops L a i z.2.1 z.2.2) c (x.record y) ?_
  intro i s
  refine Built.parts (X := Nat × Nat × Nat) _ (fun j z => ops L a (j+1) z.2.1 z.2.2) s (p.eval (.const (a+5)) x y) ?_
  intro j t
  refine Built.parts (X := Nat × Nat × Nat) _ (fun k z => ops L a (k+2) z.2.1 z.2.2) t (x.pair y) ?_
  intro k u
  refine Built.parts (X := Nat × Nat × Nat) _ (fun m z => ops L a (m+3) z.2.1 z.2.2) u x.left ?_
  intro m v
  refine Built.parts (X := Nat × Nat × Nat) _ (fun n z => ops L a (n+4) z.2.1 z.2.2) v x.right ?_
  intro n w
  exact p.eval w x y

end FiniteCopy
