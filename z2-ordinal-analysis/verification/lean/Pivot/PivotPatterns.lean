import PivotRows

/-! Countably many finite positive diagrams suffice to close a collection
of tree labels. The coding in this auxiliary proof has no role in the order. -/
namespace FiniteCopy.Ranks
noncomputable section
open Classical

def vec (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pair (vec f n) (f n)

theorem vec_eq {f g : Nat → Nat} {n : Nat} (e : vec f n = vec g n) :
    ∀ i, i < n → f i = g i := by
  induction n with
  | zero => exact fun _ lt => False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    rw [vec,vec] at e
    obtain ⟨left,right⟩ := pair_eq e
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|l
    · exact right
    exact ih left i l

def bit (p : Prop) := if p then 1 else 0

theorem bit_true {p q : Prop} (e : bit p = bit q) (h : p) : q := by
  rw [bit, if_pos h, bit] at e
  exact Classical.byContradiction fun no => by rw [if_neg no] at e; contradiction

def pin (t : Tree) (x : Level) : Nat :=
  if ex : ∃ n, Level.tree (t.cover n) = x then ex.choose + 1 else 0

theorem pin_eq {t : Tree} {x y : Level} (e : pin t x = pin t y) (lt : x ◁ .tree t) : y = x := by
  have ex : ∃ n, Level.tree (t.cover n) = x := by
    cases x with
    | top => exact False.elim lt
    | tree u =>
      obtain ⟨n,rfl⟩ := Tree.cover_below (x := u) (t := t) lt
      exact ⟨n,rfl⟩
  rw [pin,dif_pos ex,pin] at e
  split at e
  · next ey =>
    have p := ey.choose_spec
    rw [← Nat.succ.inj e] at p
    exact p.symm.trans ex.choose_spec
  contradiction

def pattern (h : Nat) (F : Rel) (t : Tree) (n : Nat) (u : Word) :=
  vec (fun i => pair (pin t (u i)) (pair
    (vec (fun s => bit (F s (u i) .top)) (h+1))
    (vec (fun j => vec (fun s => bit (F s (u i) (u j))) (h+1)) n))) n

variable {n h s : Nat} {F : Rel} {t : Tree} {u v : Word}

theorem pattern_eq (e : pattern h F t n u = pattern h F t n v) :
    Fixes n u v (.tree t) ∧ Internal h F n u v ∧ Boundary (h+1) F n u v .top .top := by
  have atI := vec_eq e
  refine ⟨fun i li => pin_eq (pair_eq (atI i li)).1,?_,?_⟩
  · intro i li j lj k lk
    have ij := vec_eq (pair_eq (pair_eq (atI i li)).2).2 j lj
    exact bit_true (vec_eq ij k (Nat.lt_succ_of_le lk))
  intro i li k lk
  exact bit_true (vec_eq (pair_eq (pair_eq (atI i li)).2).1 k lk)

/-- For each key choose one tuple realizing it, with arbitrary entries
when no tuple realizes it. -/
def sample (h : Nat) (F : Rel) (t : Tree) (n key : Nat) : Word :=
  if ex : ∃ u, Under n u .top ∧ pattern h F t n u = key then ex.choose
  else fun _ => .tree .tip

theorem sample_spec (h : Nat) (F : Rel) (t : Tree) (p : Under n u .top) :
    let v := sample h F t n (pattern h F t n u)
    Under n v .top ∧ pattern h F t n u = pattern h F t n v := by
  have ex : ∃ v, Under n v .top ∧ pattern h F t n v = pattern h F t n u := ⟨u,p,rfl⟩
  dsimp only [sample]
  rw [dif_pos ex]
  exact ⟨ex.choose_spec.1,ex.choose_spec.2.symm⟩

def lowerTree : Level → Tree
  | .tree u => u
  | .top => .tip

def grow (h : Nat) (F : Rel) (t : Tree) := Tree.node fun i =>
  if i = 0 then t else
    let p := unpack (i-1)
    let q := unpack p.2
    lowerTree (sample h F t p.1 q.1 q.2)

theorem grow_old (h : Nat) (F : Rel) (t : Tree) : t.Below (grow h F t) :=
  ⟨0, .inl rfl⟩

theorem grow_under (p : Under n v .top) {key : Nat}
    (e : v = sample h F t n key) : Under n v (.tree (grow h F t)) := by
  intro i li
  obtain ⟨x,hx⟩ := below_top (p i li)
  rw [hx]
  change x.Below (grow h F t)
  refine ⟨pair n (pair key i)+1, .inl ?_⟩
  simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, unpack_pair]
  change x = lowerTree (sample h F t n key i)
  rw [←e,hx]
  rfl

theorem grow_spec (h : Nat) (F : Rel) (t : Tree) (hu : Under n u .top) :
    ∃ v, Under n v (.tree (grow h F t)) ∧ Fixes n u v (.tree t) ∧
      Internal h F n u v ∧ Boundary (h+1) F n u v .top .top := by
  obtain ⟨p,e⟩ := sample_spec h F t hu
  exact ⟨_, grow_under p rfl, pattern_eq e⟩

end
end FiniteCopy.Ranks
