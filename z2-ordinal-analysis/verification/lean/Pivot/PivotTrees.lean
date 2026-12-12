import Init

/-! An external supply of ranks. A proper subtree is smaller. There is
no quotient by isomorphism and no use of an ordinal library. -/
namespace FiniteCopy.Ranks

inductive Tree where
  | tip
  | node (children : Nat → Tree)

def Tree.Below (x : Tree) : Tree → Prop
  | .tip => False
  | .node f => ∃ n, x = f n ∨ x.Below (f n)

namespace Tree

variable {x y z : Tree} {f : Nat → Tree}

theorem child (f : Nat → Tree) (n : Nat) : (f n).Below (node f) := ⟨n, .inl rfl⟩

theorem Below.trans (xy : x.Below y) (yz : y.Below z) : x.Below z := by
  induction z with
  | tip => exact False.elim yz
  | node f ih =>
    rw [Below] at yz ⊢
    obtain ⟨n,rfl|lt⟩ := yz
    · exact ⟨n,.inr xy⟩
    exact ⟨n,.inr (ih n lt)⟩

theorem wf : WellFounded Below := by
  constructor
  intro t
  induction t with
  | tip => exact .intro _ (fun _ h => False.elim h)
  | node f ih =>
    refine .intro _ ?_
    intro y h
    rw [Below] at h
    obtain ⟨n,rfl|lt⟩ := h
    · exact ih n
    exact Acc.inv (ih n) lt

end Tree

/-- One formal point over all countably branching trees. -/
inductive Level where
  | tree (t : Tree)
  | top

def Before : Level → Level → Prop
  | .tree x, .tree y => x.Below y
  | .tree _, .top => True
  | .top, _ => False

infix:50 " ◁ " => Before

theorem Before.trans {x y z : Level} (xy : x ◁ y) (yz : y ◁ z) : x ◁ z := by
  cases x <;> cases y <;> cases z <;> simp only [Before] at xy yz ⊢ <;> try contradiction
  exact xy.trans yz

theorem before_wf : WellFounded Before := by
  have all : ∀ t, Acc Before (.tree t) := by
    intro t
    induction t using Tree.wf.induction with
    | h t ih =>
      refine .intro _ ?_
      rintro (_|_)
      · intro lt; exact ih _ lt
      exact fun e => False.elim e
  constructor
  rintro (t|_)
  · exact all t
  refine .intro _ ?_
  rintro (y|_)
  · exact fun _ => all y
  exact fun e => False.elim e

theorem Before.ne {x y : Level} (h : x ◁ y) : x ≠ y := by
  rintro rfl
  induction x using before_wf.induction with
  | h x ih => exact ih _ h h

theorem below_top {x : Level} (h : x ◁ .top) : ∃ y, x = .tree y := by
  cases x with
  | top => exact False.elim h
  | tree t => exact ⟨t,rfl⟩

/-- A pairing with disjoint intervals for different sums. -/
def pair (a b : Nat) := (a+b)*(a+b) + a

theorem band (a b : Nat) : pair a b < (a+b+1)*(a+b+1) := by
  rw [pair, Nat.succ_mul, Nat.mul_succ]
  omega

theorem pair_lt {a b c d : Nat} (h : a+b < c+d) : pair a b < pair c d :=
  Nat.lt_of_lt_of_le (band a b)
    (Nat.le_trans (Nat.mul_le_mul h h) (Nat.le_add_right _ _))

theorem pair_eq {a b c d : Nat} (h : pair a b = pair c d) : a = c ∧ b = d := by
  rcases Nat.lt_trichotomy (a+b) (c+d) with lt|eq|lt
  · exact (Nat.ne_of_lt (pair_lt lt) h).elim
  · rw [pair, pair, eq] at h
    omega
  exact (Nat.ne_of_lt (pair_lt lt) h.symm).elim

noncomputable def unpack (n : Nat) : Nat × Nat := by
  classical
  exact if h : ∃ p : Nat × Nat, pair p.1 p.2 = n then h.choose else (0,0)

theorem unpack_pair (a b : Nat) : unpack (pair a b) = (a,b) := by
  have w : ∃ p : Nat × Nat, pair p.1 p.2 = pair a b := ⟨(a,b),rfl⟩
  rw [unpack, dif_pos w]
  exact Prod.ext (pair_eq w.choose_spec).1 (pair_eq w.choose_spec).2

/-- The downset of a proper point has an explicit enumeration, possibly
with repetitions and extra entries. -/
noncomputable def Tree.cover : Tree → Nat → Tree
  | .tip, _ => .tip
  | .node f, k =>
    let p := unpack k
    match p.2 with
    | 0 => f p.1
    | i+1 => (f p.1).cover i

theorem Tree.cover_below {x t : Tree} (h : x.Below t) : ∃ n, t.cover n = x := by
  induction t with
  | tip => exact False.elim h
  | node f ih =>
    rw [Below] at h
    obtain ⟨n,rfl|lt⟩ := h
    · exact ⟨pair n 0, by rw [cover,unpack_pair]⟩
    obtain ⟨k,eq⟩ := ih n lt
    refine ⟨pair n (k+1), ?_⟩
    rw [cover,unpack_pair]
    exact eq

end FiniteCopy.Ranks
