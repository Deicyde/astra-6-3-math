import PivotBridge
import PivotDiagonal

/-! Bounds on the least zero of the actual test occurring in the proof.
The existential assertion in 'witness' uses only a supplied finite
emptying equation. Only 'halts' needs the well-foundedness theorem. -/
namespace FiniteCopy
namespace Search

def code (R : Arithmetic) (n t : Nat) := R.lang.aux 0 n t
def live (R : Arithmetic) (n t : Nat) := R.lang.aux 1 n t

def Running (R : Arithmetic) (n t : Nat) := ∀ i, i < t → live R n i = 1
def BooleanTest (R : Arithmetic) := ∀ n t, live R n t = 0 ∨ live R n t = 1
def First (R : Arithmetic) (n t : Nat) := Running R n t ∧ live R n t = 0

def road (n : Nat) : Nat → List Nat
  | 0 => [n]
  | t+1 => road n t ++ [0]

variable {R : Arithmetic} {n i k t x : Nat}

theorem Equations.entry (a : Equations R) (n : Nat) : R.lang.append 0 n = code R n 0 := by
  have h := R.law 0 (fun _ => n)
  rw [a.start] at h
  exact h

theorem Equations.move (a : Equations R) (n t : Nat) :
    R.lang.append (code R n t) 0 = code R n (t+1) := by
  have h := R.law 1 (fun | 0 => n | 1 => t | _ => 0)
  rw [a.step] at h
  exact h

theorem Equations.start_test (a : Equations R) (n : Nat) :
    R.lang.test 0 (code R n 0) = 1 := by
  have h := R.law 4 (fun _ => n)
  rw [a.first] at h
  exact h

theorem Equations.later_test (a : Equations R) (n t : Nat) :
    R.lang.test 0 (code R n (t+1)) = live R n t := by
  have h := R.law 3 (fun | 0 => n | _ => t)
  rw [a.look] at h
  exact h

theorem road_len (n t : Nat) : (road n t).length = t+1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [road,List.length_append,ih,List.length_singleton]

theorem road_small (h : n ≤ x) (t : Nat) : Within x (road n t) := by
  induction t with
  | zero =>
    intro i e
    rw [road,List.mem_singleton] at e
    exact e ▸ h
  | succ t ih =>
    rw [road]
    apply ih.append
    intro i e
    rw [List.mem_singleton] at e
    omega

theorem Equations.road_ok (a : Equations R) (r : Running R n t) :
    History.Legal R.lang 0 (road n t) ∧ (History.build R.lang (road n t)).current = code R n t := by
  induction t with
  | zero =>
    have e := a.entry n
    refine ⟨?_,e⟩
    change ∀ p ∈ [(0,n)], R.lang.test 0 (R.lang.append p.1 p.2) = 1
    intro p hp
    rw [List.mem_singleton] at hp
    rw [hp]
    exact (congrArg (R.lang.test 0) e).trans (a.start_test _)
  | succ t ih =>
    obtain ⟨legal,cur⟩ := ih (fun i l => r _ (Nat.lt_succ_of_lt l))
    rw [road, History.legal_snoc, History.build_snoc]
    have e := (congrArg (fun i => R.lang.append i 0) cur).trans (a.move _ _)
    exact ⟨⟨legal,(congrArg (R.lang.test 0) e).trans
      ((a.later_test _ _).trans (r t (Nat.lt_succ_self t)))⟩,e⟩

theorem BooleanTest.dichotomy (s : BooleanTest R) (n t : Nat) :
    Running R n t ∨ ∃ i, i < t ∧ First R n i := by
  induction t with
  | zero => exact .inl (fun _ h => False.elim (Nat.not_lt_zero _ h))
  | succ t ih =>
    rcases ih with run|⟨i,l,h⟩
    · rcases s n t with z|o
      · exact .inr ⟨t,Nat.lt_succ_self t, run,z⟩
      exact .inl (fun i l => if h : i < t then run i h else (show i = t by omega) ▸ o)
    exact .inr ⟨i,Nat.lt_succ_of_lt l,h⟩

theorem First.unique (h : First R n i) (q : First R n k) : i = k := by
  rcases Nat.lt_trichotomy i k with l|l|l
  · have a := q.1 i l
    have b := h.2
    omega
  · exact l
  have a := h.1 k l
  have b := q.2
  omega

end Search
open Search

variable {R : Arithmetic} {p : Proof} {l c n t x : Nat}

/-- The prescribed test stops before the matrix empties. Even a further
two iterates beyond the number of negative tests fit into the budget. -/
theorem Proof.witness (q : Equations R) (s : BooleanTest R) (maj : R.lang.Major l c)
    (pr : p.accepts R [rhs total] = true)
    (b : p.toSearch.offset R l c ≤ x) (h : n ≤ x)
    (done : EmptyAt p.seedHeight x t) :
    ∃ i, First R n i ∧ i+3 < t ∧ schedule (costLevel l) x (i+2) < x+t := by
  rw [←p.toSearch_height] at done
  have every (i : Nat) (r : Running R n i) : schedule (costLevel l) x (i+2) < x+t := by
    have m := greedy_bound maj (toSearch_ok q pr) b done (q.road_ok r).1
      ((road_small h i).follows _)
    rw [road_len] at m
    exact m
  rcases s.dichotomy n t with run|⟨i,_,f⟩
  · have hi := every t run
    have lo := schedule_ge (costLevel l) x (t+2)
    omega
  have hi := every i f.1
  have lo := schedule_ge (costLevel l) x (i+2)
  exact ⟨i,f,by omega,hi⟩

theorem Proof.halts (q : Equations R) (s : BooleanTest R) (maj : R.lang.Major l c)
    (pr : p.accepts R [rhs total] = true) (n : Nat) : ∃ i, First R n i := by
  obtain ⟨_,m⟩ := greedy_total p.seedHeight (n+p.toSearch.offset R l c)
  obtain ⟨i,f,_⟩ := witness q s maj pr (Nat.le_add_left _ _) (Nat.le_add_right _ _) m
  exact ⟨i,f⟩

theorem Proof.diagonal_witness (q : Equations R) (s : BooleanTest R) (maj : R.lang.Major l c)
    (pr : p.accepts R [rhs total] = true)
    (done : EmptyAt p.seedHeight (p.toSearch.affine R l c n) t) :
    ∃ i, First R n i ∧ schedule n n (i+2) < p.toSearch.affine R l c n + t := by
  rw [←p.toSearch_height] at done
  have every (i : Nat) (r : Running R n i) :
      schedule n n (i+2) < p.toSearch.affine R l c n + t := by
    have m := diagonal maj (toSearch_ok q pr) done (q.road_ok r).1
      ((road_small (Nat.le_refl n) i).follows _)
    rw [road_len] at m
    exact m
  rcases s.dichotomy n (p.toSearch.affine R l c n + t) with run|⟨i,_,f⟩
  · have hi := every _ run
    have lo := schedule_ge n n (p.toSearch.affine R l c n + t+2)
    omega
  exact ⟨i,f,every i f.1⟩

end FiniteCopy
