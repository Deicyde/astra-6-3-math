import PivotArrayWF

/-! A finite budget along the canonical native paths. All vertices of a
graph in 'Graph.Path' are nonempty, so the length bound is strict. -/
namespace FiniteCopy

def Fits (x : Nat) : List Nat → Prop
  | [] => True
  | i::u => i ≤ x ∧ Fits (x+1) u

def Safe (G : Graph) (x t : Nat) :=
  ∀ (u : List Nat) (F : Graph), G.Path u F → Fits x u → u.length < t

def linear (x : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => x :: linear (x+1) n

def EmptyAt (h x t : Nat) :=
  Matrix.play (YesMetaZFC.BMS.seed h) (linear x t) = []

def Within (b : Nat) (u : List Nat) := ∀ i ∈ u, i ≤ b

variable {G F H : Graph} {A : Action} {a b x y k j i v d r h t n m : Nat}
  {u w : List Nat}

theorem Fits.higher (p : Fits x u) (le : x ≤ y) : Fits y u := by
  induction u generalizing x y with
  | nil => trivial
  | cons i u ih =>
    rw [Fits] at p ⊢
    exact ⟨Nat.le_trans p.1 le,ih p.2 (Nat.succ_le_succ le)⟩

theorem Fits.append (p : Fits x u) (q : Fits (x+u.length) w) : Fits x (u++w) := by
  induction u generalizing x with
  | nil => exact q
  | cons i u ih =>
    rw [Fits] at p
    rw [List.cons_append,Fits]
    exact ⟨p.1,ih p.2 (q.higher (by rw [List.length_cons]; omega))⟩

theorem Within.fits (p : Within x u) : Fits x u := by
  induction u with
  | nil => trivial
  | cons i u ih =>
    rw [Fits]
    exact ⟨p _ List.mem_cons_self,(ih (fun _ h => p _ (List.mem_cons_of_mem _ h))).higher
      (Nat.le_succ _)⟩

theorem Within.append (p : Within x u) (q : Within x w) : Within x (u++w) := by
  intro i e
  exact (List.mem_append.mp e).elim (p i) (q i)

theorem Safe.pos (q : Safe G x t) : 0 < t := q [] G (.nil _) (by trivial)

theorem Safe.relax (s : Safe G x t) (b : y ≤ x) (l : t ≤ n) : Safe G y n :=
  fun u H p ok => Nat.lt_of_lt_of_le (s u H p (ok.higher b)) l

theorem Safe.travel (s : Safe G x t) (p : G.Path u F) (q : Fits x u) :
    Safe F (x+u.length) (t-u.length) := by
  intro w H z h
  have l := s _ H (p.append z) (q.append h)
  rw [List.length_append] at l
  omega

theorem Safe.path (s : Safe G x t) (p : G.Path u F) (q : Fits x u) (ne : u ≠ []) :
    Safe F (x+1) (t-1) := by
  have l := List.length_pos_iff.mpr ne
  exact (s.travel p q).relax (by omega) (by omega)

theorem Safe.digit (s : Safe G x t) (p : G.Native i F) (l : i ≤ x) :
    Safe F (x+1) (t-1) :=
  s.path (.cons p (.nil _)) (by rw [Fits];exact ⟨l,trivial⟩) (by simp)

theorem Graph.segment_within (l : v ≤ x) (b a t : Nat) : Within x (segment b a v t) := by
  intro i e
  rcases List.mem_cons.mp e with rfl|h
  · exact l
  have e := (List.mem_replicate.mp h).2
  rw [e]
  exact Nat.zero_le _

theorem Graph.prepare_within (pos : 0 < x) (l : v ≤ x) (G : Graph) (h a r t n : Nat) :
    Within x (prepare h a r v t n G) := by
  induction n generalizing G with
  | zero => exact segment_within l _ _ _
  | succ n ih =>
    rw [prepare]
    split
    · exact segment_within l _ _ _
    exact (segment_within (show 1 ≤ x from pos) _ _ _).append (ih _)

theorem Action.Valid.fits_budget (q : A.Valid G) (l : A.digit ≤ x) (h : Nat) :
    Fits x (A.digits h G) :=
  (Graph.prepare_within (Nat.lt_of_lt_of_le q.digit l) l G h _ _ _ _).fits

theorem Safe.action (s : Safe G x t) (f : G.Forest) (ht : G.Height h)
    (q : A.Valid G) (l : A.digit ≤ x) : Safe (A.result G) (x+1) (t-1) :=
  s.path (q.path f ht) (q.fits_budget l _) (Action.digits_ne _ _ _)

end FiniteCopy
