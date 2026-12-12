import PivotSelection

/-! Literal native digits in the row-graph presentation.  Only arrows between
nonempty words are needed.  Unused bits are immaterial. -/
namespace FiniteCopy.Graph

variable {A B C G : Graph} {a b c x y j k r t v h n : Nat}

/-- Agreement through the end of the shorter graph A. -/
structure Initial (A B : Graph) : Prop where
  length : A.last ≤ B.last
  agree : ∀ j x y, y ≤ A.last → (A.Edge j x y ↔ B.Edge j x y)

structure Same (A B : Graph) : Prop where
  last : A.last = B.last
  edges : ∀ j x y, A.Edge j x y ↔ B.Edge j x y

theorem Same.refl (G : Graph) : G.Same G := ⟨rfl, fun _ _ _ => Iff.rfl⟩

theorem Same.symm (e : A.Same B) : B.Same A :=
  ⟨e.last.symm, fun _ _ _ => (e.edges _ _ _).symm⟩

theorem Same.trans (e : A.Same B) (i : B.Same C) : A.Same C :=
  ⟨e.last.trans i.last, fun _ _ _ => (e.edges _ _ _).trans (i.edges _ _ _)⟩

theorem Initial.same (p : A.Initial B) (eq : A.last = B.last) : A.Same B := by
  refine ⟨eq, fun j x y => ?_⟩
  by_cases h : y ≤ A.last
  · exact p.agree j x y h
  exact ⟨fun t => (h t.le_last).elim, fun t => (h (eq.symm ▸ t.le_last)).elim⟩

theorem Initial.trans (p : A.Initial B) (q : B.Initial C) : A.Initial C :=
  ⟨Nat.le_trans p.length q.length, fun j x y l =>
    (p.agree j x y l).trans (q.agree j x y (Nat.le_trans l p.length))⟩

theorem copy_initial (G : Graph) (a r : Nat) {t u : Nat} (lt : t ≤ u) :
    (G.copy a r t).Initial (G.copy a r u) := by
  refine ⟨lt, ?_⟩
  intro j x y yt
  change y ≤ t at yt
  have yu := Nat.le_trans yt lt
  simp only [Edge, copy, yt, yu]

/-- One positive canonical digit, or a deletion with digit zero. -/
inductive Native : Graph → Nat → Graph → Prop where
  | expand {G B : Graph} {a r v : Nat} (top : G.Top a r) (pos : 0 < v)
      (size : B.last + 1 = G.last + (G.last - a) * v)
      (data : B.Same (G.copy a r B.last)) : Native G v B
  | delete {G B : Graph} (size : B.last + 1 = G.last) (data : B.Initial G) : Native G 0 B

/-- All intermediate states must be legal on their own displayed digit. -/
inductive Path : Graph → List Nat → Graph → Prop where
  | nil (G : Graph) : Path G [] G
  | cons {G B C : Graph} {v : Nat} {u : List Nat} :
      G.Native v B → B.Path u C → Path G (v :: u) C

theorem Path.append {u w : List Nat} (p : A.Path u B) (q : B.Path w C) :
    A.Path (u ++ w) C := by
  induction p with
  | nil => exact q
  | cons e _ ih => exact .cons e (ih q)

theorem Native.congr_right (p : A.Native v B) (q : C.Same B) : A.Native v C := by
  cases p with
  | expand top pos size data =>
    apply Native.expand top pos (by rwa [q.last])
    rw [q.last]
    exact q.trans data
  | delete size data =>
    refine Native.delete (by rwa [q.last]) ⟨?_, ?_⟩
    · rw [q.last]
      exact data.length
    intro j x y l
    exact (q.edges _ _ _).trans (data.agree j x y (q.last ▸ l))

theorem Path.congr_right {u : List Nat} (p : A.Path u B) (ne : u ≠ []) (q : C.Same B) :
    A.Path u C := by
  induction p generalizing C with
  | nil => contradiction
  | @cons G M N v l step rest ih =>
    cases l with
    | nil =>
      cases rest
      exact .cons (step.congr_right q) (.nil _)
    | cons => exact .cons step (ih (by simp only [ne_eq, reduceCtorEq, not_false_eq_true]) q)

theorem copy_deletions (G : Graph) (a r t n : Nat) :
    (G.copy a r (t+n)).Path (List.replicate n 0) (G.copy a r t) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons (.delete rfl (copy_initial G a r (Nat.le_succ (t+n)))) ih

/-- A digit and the subsequent zero digits truncating through t. -/
def segment (b a v t : Nat) : List Nat := v :: List.replicate (b + (b-a)*v - (t+1)) 0

theorem Top.segment_path (top : G.Top a r) (pos : 0 < v)
    (fits : t+1 ≤ G.last + (G.last-a)*v) :
    G.Path (segment G.last a v t) (G.copy a r t) := by
  let n := G.last + (G.last-a)*v - (t+1)
  refine .cons (B := G.copy a r (t+n)) (.expand top pos ?_ (Same.refl _))
    (copy_deletions G a r t n)
  change t+n+1 = _
  unfold n
  omega

/-- The reset used to remove the first predecessor without changing the width. -/
def reset (G : Graph) (a r : Nat) : Graph := G.copy a r G.last

theorem Top.reset_path (top : G.Top a r) :
    G.Path (segment G.last a 1 G.last) (G.reset a r) :=
  top.segment_path (Nat.lt_succ_self 0) (by rw [Nat.mul_one]; have := top.edge.lt; omega)

/-- A reset on a higher or equal row does not affect the result of any
subsequent pivot on the requested row with the same retained endpoint. -/
theorem Forest.reset_same (f : G.Forest) (top : G.Top a k) (rk : r ≤ k)
    {p : Nat} (pb : p < G.last) (t : Nat) :
    ((G.reset a k).copy p r t).Same (G.copy p r t) := by
  · have fix : ∀ {j x y}, y < G.last → ((G.reset a k).Edge j x y ↔ G.Edge j x y) :=
      fun {_ _ _} l => copy_prefix top.edge.lt (Nat.le_of_lt l) l
    refine ⟨rfl, fun j x y => ?_⟩
    by_cases loc : Local p G.last x y
    · have loc' : Local p (G.reset a k).last x y := loc
      rw [copy_local loc', copy_local loc]
      exact and_congr_right (fun _ => and_congr_right (fun _ => fix (old_lt pb y)))
    have loc' : ¬Local p (G.reset a k).last x y := loc
    rw [copy_cross loc', copy_cross loc]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun jr => ?_
    exact and_congr (f.copy_below top.edge (Nat.le_refl _) (Nat.lt_of_lt_of_le jr rk))
      (or_congr Iff.rfl (fix (old_lt pb y)))

end FiniteCopy.Graph
