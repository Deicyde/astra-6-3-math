import PivotTime

/-! The rate may vary with the input while the matrix height is fixed.
The price is linear in the number of leaves for a fixed proof. -/
namespace FiniteCopy

def Code.base (r : Code) (k c : Nat) := max c (max r.cost (cap (k+2) r.initial))

def Proof.base (R : Arithmetic) (p : Proof) (k c : Nat) := (p.compile R).base k c

variable {T : Task} {R : Arithmetic} {k l c e x y n t i : Nat} {w : List Nat}
  {r : Code} {p : Proof} {s : State}

theorem State.Small.mono (h : s.Small x) (le : x ≤ y) : s.Small y :=
  ⟨h.board.mono le,h.control.mono le⟩

theorem covered_at (maj : T.lang.Major l c) (lk : costLevel l ≤ k)
    (done : EmptyAt (T.colors+1) x t) (b : r.base k c ≤ x)
    (pr : Proves T.arith (Challenge.context T.testId) r) (sz : r.maxRow < T.colors)
    (legal : History.Legal T.lang T.testId w) (letters : Follows k x w) :
    Covered T r k x t w := by
  rw [Code.base] at b
  rw [←List.reverse_reverse w] at legal letters ⊢
  generalize w.reverse = v at legal letters ⊢
  induction v with
  | nil =>
    have s : r.cost ≤ x+1 := by omega
    have m := done.fund (Nat.lt_trans (by decide : 0 < 5) T.space)
      (show cap (k+2) r.initial ≤ x by omega)
    exact ⟨⟨⟨fun _ => trivial,fun _ e => (List.not_mem_nil e).elim⟩,s⟩,m⟩
  | cons i v ih =>
    rw [List.reverse_cons] at legal letters ⊢
    obtain ⟨old,next⟩ := History.legal_snoc.mp legal
    obtain ⟨f,g⟩ := letters.snoc
    have h := ih old f
    have ok := Trace.certified pr sz old
    rw [←ok.history] at next
    have high := schedule_ge k x v.reverse.length
    obtain ⟨digit,size⟩ := h.size.priced maj (by omega) (by omega) g
    have upper := rate_level lk (schedule k x v.reverse.length)
    have spent := h.paid.next (ok.checked.act next).move (Nat.le_trans digit upper)
    constructor
    · rw [List.length_append,List.length_singleton,schedule_next,Trace.read_snoc]
      exact size.mono upper
    rw [List.length_append,List.length_singleton,schedule_next,Trace.read_snoc]
    exact spent

theorem Proof.variable_rate (maj : R.lang.Major l c) (ok : p.accepts R (question e) = true)
    (lk : costLevel l ≤ k) (b : p.base R k c ≤ x) (done : EmptyAt p.seedHeight x t)
    (legal : History.Legal R.lang e w) (letters : Follows k x w) :
    schedule k x (w.length+1) < x+t := by
  rw [←p.colors R e] at done
  have h := covered_at (T := Task.forCode R e (p.compile R)) maj lk done b
    (p.accepted ok) (Nat.lt_succ_of_le (Nat.le_max_right _ _)) legal letters
  rw [schedule_next]
  exact h.paid.deadline

theorem iterate_levels (l : i ≤ k) (le : x ≤ y) (n : Nat) :
    iterate (rate i) x n ≤ iterate (rate k) y n := by
  induction n generalizing x y with
  | zero => exact le
  | succ n ih => exact ih (Nat.le_trans (rate_level l _) (rate_mono _ le))

/-- For a given proof this is affine in n. The offset has no dependence
on the length of the input word or on the empty time. -/
def Proof.affine (R : Arithmetic) (p : Proof) (l c n : Nat) :=
  (n+costLevel l+2) * ((p.compile R).initial+1) + c + (p.compile R).cost + n

theorem Proof.affine_spec (R : Arithmetic) (p : Proof) (l c n : Nat) :
    p.base R (n+costLevel l) c ≤ p.affine R l c n ∧ n ≤ p.affine R l c n := by
  have q := cap_len (by omega : 0 < n+costLevel l+2) (p.compile R).initial
  unfold base Code.base affine
  omega

/-- A fixed height covers the diagonal schedule, including inputs that
grow according to that schedule. -/
theorem Proof.diagonal (maj : R.lang.Major l c) (ok : p.accepts R (question e) = true)
    (done : EmptyAt p.seedHeight (p.affine R l c n) t)
    (legal : History.Legal R.lang e w) (letters : Follows n n w) :
    schedule n n (w.length+1) < p.affine R l c n + t := by
  obtain ⟨base,le⟩ := affine_spec R p l c n
  have step (i : Nat) : schedule n n i ≤ schedule (n+costLevel l) (p.affine R l c n) i :=
    iterate_levels (Nat.le_add_right _ _) (Nat.succ_le_succ le) i
  exact Nat.lt_of_le_of_lt (step _) (variable_rate maj ok (Nat.le_add_left _ _) base
    done legal (fun u a v q => Nat.le_trans (letters u a v q) (step _)))

end FiniteCopy
