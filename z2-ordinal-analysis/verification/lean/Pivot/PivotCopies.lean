import PivotClosure

/-! Repeating a finite block inside an interval of the well-founded
relation. At the successor step it suffices to pin the immediately
preceding copy. Transitivity supplies all earlier crossings. -/
namespace FiniteCopy.Ranks

structure Cut (h r a b : Nat) (u : Word) : Prop where
  inside : a < b
  pos : 0 < r
  low : r ≤ h+1
  below : Under b u (u b)
  pivot : Row h r (u a) (u b)

structure Block (h r a b : Nat) (u v : Word) : Prop where
  under : Under b v (u a)
  fixed : Fixes b u v (u a)
  rows : Internal h (Row h) b u v
  links : Boundary r (Row h) b u v (u b) (u a)

def Cross (h r a b : Nat) (u w v : Word) :=
  Boundary r (Row h) b u w (u b) (v a)

variable {h r a b x y z i j k : Nat} {u v w t : Word}

theorem Cut.first (p : Cut h r a b u) : ∃ v, Block h r a b u v := by
  obtain ⟨v,lo,pin,g,edge⟩ := p.pivot.moves p.pos b u p.below
  exact ⟨v,lo,pin,g,edge⟩

def join (b : Nat) (u w : Word) : Word := fun i => if i < b then u i else w (i-b)

theorem join_l (u w : Word) (lt : i < b) : join b u w i = u i := by
  rw [join, if_pos lt]

theorem join_r (u w : Word) (b i : Nat) : join b u w (b+i) = w i := by
  rw [join, if_neg (by omega),Nat.add_sub_cancel_left]

theorem Cut.more (p : Cut h r a b u) (d : Block h r a b u w) :
    ∃ v, Block h r a b u v ∧ Cross h r a b u w v := by
  have low : Under (b+b) (join b u w) (u b) := by
    intro i li
    rw [join]
    split
    · next e => exact p.below i e
    exact (d.under (i-b) (by omega)).trans p.pivot.before
  obtain ⟨v,lo,pin,g,ed⟩ := p.pivot.moves p.pos _ _ low
  refine ⟨v,⟨fun i l => lo i (by omega),?_,?_,?_⟩,?_⟩
  · intro i li q
    have e := pin i (show i < b+b by omega)
    rw [join_l _ _ li] at e
    exact e q
  · intro i li j lj k l
    have e := g i (by omega) j (by omega) k l
    rw [join_l _ _ li, join_l _ _ lj] at e
    exact e
  · intro i li k l
    have e := ed i (by omega) k l
    rw [join_l _ _ li] at e
    exact e
  intro i li k l e
  have ab := p.inside
  have rk := p.low
  have q := g (b+i) (by omega) a (by omega) k (by omega)
  have fix := pin (b+i) (by omega)
  rw [join_r] at fix
  rw [join_r, join_l _ _ ab, fix (d.under i li)] at q
  exact q (d.links i li k l e)

theorem Cut.combine (p : Cut h r a b u) (wv : Cross h r a b u w v)
    (vt : Cross h r a b u v t) : Cross h r a b u w t := by
  intro i li k lk e
  exact (wv i li k lk e).trans (vt a p.inside k lk (p.pivot.down (Nat.le_of_lt lk)))

/-- Every finite number of copies can be put below the old pivot. The
recursive choice at the successor stage uses just one finite tuple. -/
theorem Cut.copies (p : Cut h r a b u) (n : Nat) :
    ∃ C : Nat → Word, (∀ i, i ≤ n → Block h r a b u (C i)) ∧
      ∀ i j, i < j → j ≤ n → Cross h r a b u (C i) (C j) := by
  induction n with
  | zero =>
    obtain ⟨v,q⟩ := p.first
    exact ⟨fun _ => v,fun _ _ => q,fun _ _ lt l => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨C,all,pairs⟩ := ih
    obtain ⟨t,bt,link⟩ := p.more (all n (Nat.le_refl _))
    refine ⟨fun i => if i ≤ n then C i else t,?_,?_⟩
    · intro i _
      dsimp only
      split
      · next l => exact all i l
      exact bt
    intro i j l le
    have low : i ≤ n := by omega
    dsimp only
    rw [if_pos low]
    split
    · next e => exact pairs i j l e
    rcases Nat.eq_or_lt_of_le low with rfl|lt
    · exact link
    exact p.combine (pairs i n lt (Nat.le_refl _)) link

theorem Block.increasing (c : Block h r a b u v)
    (ord : ∀ i j, i < j → j < b → u i ◁ u j) (xy : x < y) (yb : y < b) :
    v x ◁ v y :=
  row_zero.mp (c.rows x (Nat.lt_trans xy yb) y yb 0 (Nat.zero_le _)
    (row_zero.mpr (ord _ _ xy yb)))

end FiniteCopy.Ranks
