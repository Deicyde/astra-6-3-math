import PivotPrice

/-! One prescribed greedy clock bounds all legal inputs with letters
under the indicated schedule. No assumption of uniform clock totality
is used in the implication. -/
namespace FiniteCopy

def Follows (k x : Nat) (w : List Nat) :=
  ∀ u i v, w = u ++ i::v → i ≤ schedule k x u.length

def Code.offset (r : Code) (l c : Nat) :=
  max c (max r.cost (cap (costLevel l+2) r.initial))

variable {T : Task} {R : Arithmetic} {k l c e x n t i : Nat} {w : List Nat}
  {r : Code} {p : Proof}

theorem Follows.snoc (h : Follows k x (w++[i])) :
    Follows k x w ∧ i ≤ schedule k x w.length := by
  refine ⟨?_, h w i [] rfl⟩
  intro u j v e
  exact h u j (v++[i]) (by rw [e,List.append_assoc,List.cons_append])

theorem Within.follows (h : Within x w) (k : Nat) : Follows k x w := by
  intro u i v e
  rw [e] at h
  have z := h i (List.mem_append.mpr (.inr List.mem_cons_self))
  have l := schedule_ge k x u.length
  omega

structure Covered (T : Task) (r : Code) (k x t : Nat) (w : List Nat) : Prop where
  size : (Trace.read T r w).state.Small (schedule k x w.length)
  paid : Funded k T.colors (schedule k x w.length) (x+t) (Trace.read T r w).label

theorem covered_start (done : EmptyAt (T.colors+1) x t) (b : r.offset l c ≤ x) :
    Covered T r (costLevel l) x t [] := by
  rw [Code.offset] at b
  have s : r.cost ≤ x+1 := by omega
  have m := done.fund (Nat.lt_trans (by decide : 0 < 5) T.space)
    (show cap (costLevel l+2) r.initial ≤ x by omega)
  exact ⟨⟨⟨fun _ => trivial,fun _ e => (List.not_mem_nil e).elim⟩,s⟩,m⟩

theorem Covered.push (h : Covered T r (costLevel l) x t w) (maj : T.lang.Major l c)
    (low : c ≤ x) (ok : Trace.Certified T w (Trace.read T r w))
    (legal : (History.build T.lang w).Admits T.lang T.testId i)
    (lbudget : i ≤ schedule (costLevel l) x w.length) :
    Covered T r (costLevel l) x t (w++[i]) := by
  rw [←ok.history] at legal
  have high := schedule_ge (costLevel l) x w.length
  obtain ⟨digit,sz⟩ := h.size.priced maj (by omega) (by omega) lbudget
  have spent := h.paid.next (ok.checked.act legal).move digit
  constructor
  · rw [List.length_append,List.length_singleton,schedule_next,Trace.read_snoc]
    exact sz
  rw [List.length_append,List.length_singleton,schedule_next,Trace.read_snoc]
  exact spent

theorem covered (maj : T.lang.Major l c) (done : EmptyAt (T.colors+1) x t)
    (b : r.offset l c ≤ x)
    (pr : Proves T.arith (Challenge.context T.testId) r) (sz : r.maxRow < T.colors)
    (legal : History.Legal T.lang T.testId w) (letters : Follows (costLevel l) x w) :
    Covered T r (costLevel l) x t w := by
  rw [← List.reverse_reverse w] at legal letters ⊢
  generalize w.reverse = v at legal letters ⊢
  induction v with
  | nil => exact covered_start done b
  | cons i v ih =>
    rw [List.reverse_cons] at legal letters ⊢
    obtain ⟨old,next⟩ := History.legal_snoc.mp legal
    obtain ⟨f,g⟩ := letters.snoc
    have low : c ≤ x := Nat.le_trans (Nat.le_max_left _ _) b
    exact (ih old f).push maj low (Trace.certified pr sz old) next g

def Proof.offset (R : Arithmetic) (p : Proof) (l c : Nat) := (p.compile R).offset l c

/-- The quantitative implication for the raw proof checker and literal BM4.
It bounds an extra iterate beyond the last input. -/
theorem Proof.greedy_bound (maj : R.lang.Major l c) (ok : p.accepts R (question e) = true)
    (b : p.offset R l c ≤ x) (done : EmptyAt p.seedHeight x t)
    (legal : History.Legal R.lang e w) (letters : Follows (costLevel l) x w) :
    schedule (costLevel l) x (w.length+1) < x+t := by
  rw [←p.colors R e] at done
  have h := covered (T := Task.forCode R e (p.compile R)) maj done b
    (p.accepted ok) (Nat.lt_succ_of_le (Nat.le_max_right _ _)) legal letters
  rw [schedule_next]
  exact h.paid.deadline

theorem Proof.length_bound (maj : R.lang.Major l c) (ok : p.accepts R (question e) = true)
    (b : p.offset R l c ≤ x) (done : EmptyAt p.seedHeight x t)
    (legal : History.Legal R.lang e w) (letters : Within x w) :
    w.length+2 < t := by
  have h := greedy_bound maj ok b done legal (letters.follows _)
  have g := schedule_ge (costLevel l) x (w.length+1)
  omega

end FiniteCopy
