import PivotRepresent

/-! Positive reachability and strict comparison in the row-graph system. -/
namespace FiniteCopy.Graph

variable {A B C G F : Graph} {i j k a b r t n h : Nat} {u v : List Nat}

theorem Same.depth (e : A.Same B) (j x : Nat) : A.depth j x = B.depth j x :=
  depth_eq (fun _ => e.edges _ _ _)

theorem Below.change (p : B.Below G) (e : A.Same B) : A.Below G := by
  unfold Below at p ⊢
  simp only [e.last,e.depth]
  exact p

theorem Same.not_below (e : A.Same B) : ¬ A.Below B :=
  fun h => (h.change e.symm).irrefl

theorem Initial.forest (p : A.Initial G) (f : G.Forest) : A.Forest where
  zero lt l := (p.agree _ _ _ l).mpr (f.zero lt (Nat.le_trans l p.length))
  down le e := (p.agree _ _ _ e.le_last).mpr (f.down le ((p.agree _ _ _ e.le_last).mp e))
  chain e l := by
    rw [p.agree _ _ _ (Nat.le_trans (Nat.le_of_lt e.lt) e.le_last),p.agree _ _ _ e.le_last]
    exact f.chain ((p.agree _ _ _ e.le_last).mp e) l
  interval xz xy yz := (p.agree _ _ _ (Nat.le_trans (Nat.le_of_lt yz.lt) yz.le_last)).mpr
    (f.interval ((p.agree _ _ _ xz.le_last).mp xz) xy ((p.agree _ _ _ yz.le_last).mp yz))

theorem Initial.height (p : A.Initial G) (ht : G.Height h) : A.Height h :=
  fun _ _ _ e => ht ((p.agree _ _ _ e.le_last).mp e)

theorem Native.height (n : G.Native i A) (ht : G.Height h) : A.Height h := by
  cases n with
  | expand _ _ _ eq => exact eq.initial.height (ht.copy _ _ _)
  | delete _ p => exact p.height ht

theorem Native.forest (n : G.Native i A) (f : G.Forest) : A.Forest := by
  cases n with
  | expand top _ _ eq => exact eq.initial.forest (f.copy top.pos top.edge _)
  | delete _ p => exact p.forest f

theorem expand_length (ab : a < G.last) (pos : 0 < i)
    (sz : A.last+1 = G.last + (G.last-a)*i) : G.last ≤ A.last := by
  have l := Nat.mul_pos (show 0 < G.last-a by omega) pos
  omega

theorem Native.below (n : G.Native i A) (f : G.Forest) : A.Below G := by
  cases n with
  | expand top pos sz eq =>
    exact (f.copy_below_word top.edge (expand_length top.edge.lt pos sz)).change eq
  | delete sz p =>
    refine ⟨G.last,Nat.le_refl _,?_,Or.inl (by omega)⟩
    intro y ly
    have bound : y ≤ A.last := by omega
    exact ⟨bound,fun _ => depth_eq (fun _ => p.agree _ _ _ bound)⟩

theorem Path.forest (p : G.Path u A) (f : G.Forest) : A.Forest := by
  induction p with
  | nil => exact f
  | cons n _ ih => exact ih (n.forest f)

theorem Path.height (p : G.Path u A) (f : G.Height h) : A.Height h := by
  induction p with
  | nil => exact f
  | cons n _ ih => exact ih (n.height f)

theorem Path.strict (p : G.Path u A) (f : G.Forest) (ne : u ≠ []) : A.Below G := by
  induction p with
  | nil => contradiction
  | @cons G B C i v n p ih =>
    cases v with
    | nil => cases p; exact n.below f
    | cons => exact (ih (n.forest f) (by simp)).trans (n.below f)

theorem Top.unique (p : G.Top a r) (q : G.Top b t) : a = b ∧ r = t := by
  have eq := Nat.le_antisymm (q.highest p.edge) (p.highest q.edge)
  subst t
  exact ⟨Nat.le_antisymm (q.nearest p.edge) (p.nearest q.edge), rfl⟩

theorem Same.top (e : A.Same B) (p : B.Top a r) : A.Top a r := by
  have same : ∀ j x, A.Edge j x A.last ↔ B.Edge j x B.last := by
    intro j x
    rw [e.last]
    exact e.edges _ _ _
  exact ⟨p.pos,(same _ _).mpr p.edge,fun _ _ t => p.highest ((same _ _).mp t),
    fun _ t => p.nearest ((same _ _).mp t)⟩

theorem Same.copy (e : A.Same B) (a r t : Nat) : (A.copy a r t).Same (B.copy a r t) := by
  refine ⟨rfl, ?_⟩
  intro j x y
  by_cases l : Local a A.last x y
  · rw [copy_local l]
    rw [e.last] at l ⊢
    rw [copy_local l, e.edges]
  rw [copy_cross l]
  rw [e.last] at l ⊢
  rw [copy_cross l]
  simp only [Over,e.edges]

theorem Native.change (p : A.Native i C) (e : B.Same A) : B.Native i C := by
  cases p with
  | expand top pos sz eq =>
    exact .expand (e.top top) pos (by rwa [e.last]) (eq.trans (e.symm.copy _ _ _))
  | delete sz s => exact .delete (sz.trans e.last.symm) (s.trans e.symm.initial)

def Reaches (G B : Graph) := ∃ u, G.Path u B ∧ u ≠ []

theorem Reaches.below (p : G.Reaches B) (f : G.Forest) : B.Below G := by
  obtain ⟨_,path,ne⟩ := p
  exact path.strict f ne

theorem Reaches.thenPath (p : G.Reaches A) (q : A.Path u B) : G.Reaches B := by
  obtain ⟨v,path,ne⟩ := p
  exact ⟨_,path.append q,by simp [ne]⟩

theorem Path.start (p : A.Path u C) (ne : u ≠ []) (e : B.Same A) : B.Path u C := by
  cases p with
  | nil => contradiction
  | cons n q => exact .cons (n.change e) q

end FiniteCopy.Graph
