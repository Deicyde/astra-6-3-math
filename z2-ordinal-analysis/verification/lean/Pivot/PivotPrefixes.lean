import PivotReach

/-! Finite comparison by synchronization at common prefixes. -/
namespace FiniteCopy.Graph

variable {A B C D G F : Graph} {a b j k r v n t x y : Nat} {p q : List Nat}

def truncate (G : Graph) (n : Nat) : Graph := ⟨n, G.mark⟩

theorem truncate_initial (G : Graph) (l : n ≤ G.last) : (G.truncate n).Initial G := by
  refine ⟨l,?_⟩
  intro j x y le
  have ly : y ≤ n := le
  simp only [Edge,truncate,ly,Nat.le_trans ly l,true_and]

theorem truncate_mono (G : Graph) (l : n ≤ t) : (G.truncate n).Initial (G.truncate t) :=
  truncate_initial (G.truncate t) l

theorem truncations (G : Graph) (n t : Nat) :
    (G.truncate (t+n)).Path (List.replicate n 0) (G.truncate t) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons (.delete rfl (truncate_mono G (Nat.le_succ _))) ih

theorem Initial.reaches (e : A.Initial B) (lt : A.last < B.last) : B.Reaches A := by
  let n := B.last - A.last
  have len : A.last+n = B.last := by unfold n; omega
  have path := truncations B n A.last
  rw [len] at path
  have eq : A.Same (B.truncate A.last) :=
    (Initial.mk (Nat.le_refl _) (fun i x y l =>
      (e.agree i x y l).trans ((truncate_initial B e.length).agree i x y l).symm)
      : A.Initial (B.truncate A.last)).same rfl
  have ne : List.replicate n 0 ≠ ([] : List Nat) := by
    intro h
    have h' := congrArg List.length h
    rw [List.length_replicate,List.length_nil] at h'
    unfold n at h'
    omega
  exact ⟨_,path.congr_right ne eq,ne⟩

theorem Native.previous (s : G.Native v A) (e : F.Initial G) (lt : F.last < G.last) :
    F.Initial A := by
  cases s with
  | expand top pos sz data =>
    have len := expand_length top.edge.lt pos sz
    refine ⟨Nat.le_trans e.length len,?_⟩
    intro j x y l
    exact (e.agree _ _ _ l).trans (((data.edges _ _ _).trans
      (copy_prefix top.edge.lt (Nat.le_trans l (Nat.le_trans e.length len))
        (Nat.lt_of_le_of_lt l lt))).symm)
  | delete sz d =>
    have le : F.last ≤ A.last := by omega
    exact ⟨le,fun i x y l => (e.agree i x y l).trans
      (d.agree i x y (Nat.le_trans l le)).symm⟩

theorem Native.same_source (u : G.Native j A) (w : G.Native k B) :
    A.Initial B ∨ B.Initial A := by
  cases u with
  | delete sz d => exact .inl (w.previous d (by omega))
  | expand top pos size data =>
    cases w with
    | delete sz d =>
      have e : B.last < G.last := by omega
      have l : G.last ≤ A.last := by
        exact expand_length top.edge.lt pos size
      refine .inr ⟨Nat.le_trans d.length l,?_⟩
      intro i x y le
      exact (d.agree _ _ _ le).trans (((data.edges _ _ _).trans
        (copy_prefix top.edge.lt (Nat.le_trans le (Nat.le_trans d.length l))
          (Nat.lt_of_le_of_lt le e))).symm)
    | expand other _ _ eq =>
      obtain ⟨rfl,rfl⟩ := other.unique top
      rcases Nat.le_total A.last B.last with l|l
      · exact .inl ((data.initial.trans (copy_initial _ _ _ l)).trans eq.symm.initial)
      exact .inr ((eq.initial.trans (copy_initial _ _ _ l)).trans data.symm.initial)

/-- Comparability by an unchanged position or a nonempty digit sequence. -/
def Related (A B : Graph) := A.Same B ∨ A.Reaches B ∨ B.Reaches A

theorem Related.symm (s : A.Related B) : B.Related A := by
  rcases s with eq|q|q
  · exact .inl eq.symm
  · exact .inr (.inr q)
  exact .inr (.inl q)

theorem Initial.finish (s : A.Initial B) (u : A.Path p C) : B.Related C := by
  rcases Nat.eq_or_lt_of_le s.length with eq|lt
  · have e := s.same eq
    by_cases ne : p = []
    · subst p
      cases u
      exact .inl e.symm
    exact .inr (.inl ⟨p,u.start ne e.symm,ne⟩)
  exact .inr (.inl ((s.reaches lt).thenPath u))

theorem compare_fuel (n : Nat) (le : p.length + q.length ≤ n)
    (u : A.Path p C) (v : B.Path q D) (s : A.Initial B) : C.Related D := by
  induction n generalizing A B C D p q with
  | zero =>
    have q0 : q = [] := List.length_eq_zero_iff.mp (by omega)
    subst q
    cases v
    exact (s.finish u).symm
  | succ n ih =>
    cases v with
    | nil => exact (s.finish u).symm
    | @cons _ B' _ j vs t v =>
      rw [List.length_cons] at le
      rcases Nat.eq_or_lt_of_le s.length with eq|lt
      · have e := s.same eq
        cases u with
        | nil => exact .inr (.inl ⟨_,.cons (t.change e) v,by simp⟩)
        | @cons _ A' _ k us z u =>
          rw [List.length_cons] at le
          rcases z.same_source (t.change e) with m|m
          · exact ih (by omega) u v m
          exact (ih (by omega) v u m).symm
      exact ih (by omega) u v (t.previous s lt)

theorem Path.compare (u : A.Path p C) (v : A.Path q D) : C.Related D :=
  compare_fuel _ (Nat.le_refl _) u v (Same.refl A).initial

end FiniteCopy.Graph
