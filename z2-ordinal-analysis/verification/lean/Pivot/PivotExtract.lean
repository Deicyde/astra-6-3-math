import PivotHierarchy
import PivotWitness

/-! From accepted proofs to primitive recursion in one literal clock
and to compulsory row counts for any proof of clock totality. -/
namespace FiniteCopy
open Search

def PR2 (f : Nat → Nat) (b : Nat → Nat → Nat) :=
  Built f (more original) (fun z => b z.2.1 z.2.2)

def Language.Primitive (L : Language) :=
  Built Nat.succ (more original) (fun z => L.eval z.1 z.2.1 z.2.2)

variable {R : Arithmetic} {p : Proof} {L : Language} {h n : Nat}
  {f g u : Nat → Nat} {b : Nat → Nat → Nat}
  {X : Type} {V : Inputs X} {a d e : X → Nat}

theorem PR2.apply (v : PR2 f b) (A : Built f V a) (D : Built f V d) :
    Built f V (fun z => b (a z) (d z)) := by
  apply Built.subst v (fun z => (0,a z,d z))
  rintro c (rfl|rfl|⟨m,_,rfl⟩)
  · exact A
  · exact D
  exact .const (m 0)

theorem PR2.transfer (v : PR2 Nat.succ b) (f : Nat → Nat) : PR2 f b :=
  Built.transfer v (Built.succ (PR.input f))

theorem Language.Primitive.eval (v : L.Primitive)
    (A : Built f V a) (D : Built f V d) (E : Built f V e) :
    Built f V (fun z => L.eval (a z) (d z) (e z)) := by
  have q := Built.transfer v (Built.succ (PR.input f))
  apply Built.subst q (fun z => (a z,d z,e z))
  rintro c (rfl|rfl|⟨m,mr,rfl⟩)
  · exact D
  · exact E
  change m = id at mr
  subst m
  exact A

theorem Language.Primitive.price (v : L.Primitive) : ∃ k, L.Major k 1 := by
  obtain ⟨k,pay⟩ := Built.pays basic_growing v
  refine ⟨k,?_⟩
  intro x r a b high l m n
  rw [←stages_succ]
  apply pay high (r,a,b)
  rintro c (rfl|rfl|⟨u,s,rfl⟩)
  · exact m
  · exact n
  change u = id at s
  subst u
  exact l

theorem Language.Primitive.live (v : R.lang.Primitive) (f : Nat → Nat) :
    PR2 f (Search.live R) :=
  v.eval (.const 6) Built.index Built.prev

def FirstOf (b : Nat → Nat → Nat) (n t : Nat) :=
  b n t = 0 ∧ ∀ i, i < t → b n i ≠ 0

def bounded (b : Nat → Nat → Nat) (n t : Nat) :=
  t - scan (fun j => b n (t-j) = 0) t

theorem bounded_first (b : Nat → Nat → Nat) {i t : Nat} (p : FirstOf b n i) (l : i ≤ t) :
    bounded b n t = i := by
  have e := scan_max (P := fun j => b n (t-j) = 0) (Nat.sub_le t i)
    (show b n (t-(t-i)) = 0 by rw [show t-(t-i) = i by omega];exact p.1)
    (by
      intro j k x
      apply Nat.le_of_not_gt
      exact fun r => p.2 _ (by omega) x)
  unfold bounded
  rw [e]
  omega

theorem Built.bounded (v : PR2 f b) (A : Built f V a) (D : Built f V d) :
    Built f V (fun z => FiniteCopy.bounded b (a z) (d z)) :=
  D.sub (D.scan (fun z i => b (a z) (d z - i) = 0)
    ((v.apply A.up (D.up.sub Built.index.succ)).eq .zero))

theorem Search.First.firstOf {i : Nat} (a : First R n i) : FirstOf (live R) n i :=
  ⟨a.2,fun j l => by rw [a.1 j l];decide⟩

/-- Exactly one call at n+C, followed by a primitive recursive readout.
The test appearing in the input proof is retained. -/
theorem Proof.one_call (q : Equations R) (s : BooleanTest R) (v : R.lang.Primitive)
    (pr : p.accepts R [rhs total] = true) :
    ∃ c, ∀ n, First R n (bounded (live R) n (duration p.seedHeight (n+c))) := by
  obtain ⟨k,m⟩ := v.price
  refine ⟨p.toSearch.offset R k 1,?_⟩
  intro n
  obtain ⟨i,f,l,_⟩ := witness q s m pr (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    (duration_empty _ _)
  rw [bounded_first _ f.firstOf (by omega)]
  exact f

theorem Proof.extract (q : Equations R) (s : BooleanTest R) (v : R.lang.Primitive)
    (pr : p.accepts R [rhs total] = true) :
    ∃ g, PR (duration p.seedHeight) g ∧ ∀ n, First R n (g n) := by
  obtain ⟨c,spec⟩ := one_call q s v pr
  exact ⟨_,Built.bounded (v.live _) (PR.input _)
    (Built.ask (Built.add (PR.input _) (.const c))),spec⟩

theorem Proof.extract_result (q : Equations R) (s : BooleanTest R) (v : R.lang.Primitive)
    (pr : p.accepts R [rhs total] = true) (post : PR2 Nat.succ b)
    (r : ∀ n i, First R n i → f n = b n i) : PR (duration p.seedHeight) f := by
  obtain ⟨g,pg,m⟩ := extract q s v pr
  exact ((post.transfer _).apply (PR.input _) pg).congr (fun n => (r n _ (m n)).symm)

theorem Proof.eventually (q : Equations R) (s : BooleanTest R) (v : R.lang.Primitive)
    (pr : p.accepts R [rhs total] = true) :
    ∃ c, ∀ n, c ≤ n → ∃ i, First R n i ∧ i+3 < duration p.seedHeight n := by
  obtain ⟨k,m⟩ := v.price
  refine ⟨p.toSearch.offset R k 1,?_⟩
  intro n l
  obtain ⟨i,f,d,_⟩ := witness q s m pr l (Nat.le_refl _) (duration_empty _ _)
  exact ⟨i,f,d⟩

/-- It suffices that no successful search can precede the first empty
matrix. Logical cuts are allowed in the measured derivation. -/
theorem Proof.height_barrier (q : Equations R) (s : BooleanTest R) (v : R.lang.Primitive)
    (pr : p.accepts R [rhs total] = true)
    (spec : ∀ n i, live R n i = 0 → EmptyAt h n i) : h < p.seedHeight := by
  obtain ⟨c,early⟩ := eventually q s v pr
  rcases Nat.lt_trichotomy h p.seedHeight with l|e|l
  · exact l
  · obtain ⟨i,f,d⟩ := early c (Nat.le_refl _)
    have hi := duration_min (spec _ _ f.2)
    rw [e] at hi
    omega
  have pos : 0 < p.seedHeight := Nat.zero_lt_succ _
  obtain ⟨m,late⟩ := clock_dominates pos l (PR.refl _)
  obtain ⟨i,f,d⟩ := early (c+m) (Nat.le_add_right _ _)
  have hi := duration_min (spec _ _ f.2)
  have lo := late (c+m) (Nat.le_add_left _ _)
  omega

end FiniteCopy
