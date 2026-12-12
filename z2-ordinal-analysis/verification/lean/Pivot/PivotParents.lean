import PivotDisplay

/-! Agreement with the recursive parent and ancestor scans of BM4. -/
namespace FiniteCopy.Matrix
open Graph YesMetaZFC.BMS

structure Returns (P : Nat → Prop) (o : Option Nat) : Prop where
  sound : ∀ x, o = some x → P x
  high : ∀ x, P x → ∃ y, o = some y ∧ x ≤ y

variable {G : Graph} {M : BMSArray} {n j h y x a k : Nat}
  {p : Nat → Bool} {o : Option Nat}

theorem greatest (n : Nat) (p : Nat → Bool) :
    Returns (fun x => x < n ∧ p x = true) (greatestBelow? n p) := by
  induction n with
  | zero =>
    exact ⟨fun _ e => by contradiction,fun _ l => (Nat.not_lt_zero _ l.1).elim⟩
  | succ n ih =>
    rw [greatestBelow?]
    split
    · next e =>
      refine ⟨?_,fun _ l => ⟨n,rfl,Nat.le_of_lt_succ l.1⟩⟩
      intro x eq
      cases eq
      exact ⟨Nat.lt_succ_self _,e⟩
    next ne =>
      refine ⟨fun x eq => ⟨Nat.lt_succ_of_lt (ih.sound x eq).1,(ih.sound x eq).2⟩,?_⟩
      rintro x ⟨l,v⟩
      have neq : x ≠ n := fun e => ne (e ▸ v)
      exact ih.high _ ⟨by omega,v⟩

theorem Returns.exact {P : Nat → Prop} (s : Returns P o) (e : P a)
    (top : ∀ i, P i → i ≤ a) : o = some a := by
  obtain ⟨x,q,l⟩ := s.high a e
  exact q.trans (congrArg some (Nat.le_antisymm (top _ (s.sound x q)) l))

theorem Returns.isSome {P : Nat → Prop} (s : Returns P o) :
    o.isSome = true ↔ ∃ i, P i := by
  constructor
  · intro e
    obtain ⟨i,q⟩ := Option.isSome_iff_exists.mp e
    exact ⟨i,s.sound i q⟩
  rintro ⟨i,q⟩
  obtain ⟨_,e,_⟩ := s.high i q
  rw [e]; rfl

def Pass (G : Graph) (j y x : Nat) :=
  G.Edge j x y ∧ G.depth (j+1) x < G.depth (j+1) y

theorem edge_pass (f : G.Forest) (e : G.Edge (j+1) x y) : Pass G j y x :=
  ⟨f.down (Nat.le_succ _) e,f.lt_depth e⟩

/-- A skipped candidate with a smaller entry forces an actual ancestor
at or to its right. Otherwise all the old predecessors would also be
predecessors of the candidate. -/
theorem pass_above (f : G.Forest) (p : Pass G j y x) :
    ∃ v, G.Edge (j+1) v y ∧ x ≤ v := by
  apply Classical.byContradiction
  intro no
  have all : ∀ i, i < y → G.Edge (j+1) i y → G.Edge (j+1) i x := by
    intro i _ iy
    have l : i < x := Nat.lt_of_not_ge (fun ge => no ⟨i,iy,ge⟩)
    exact f.interval iy l p.1
  have le := tally_mono all
  rw [tally_stops G _ (Nat.le_of_lt p.1.lt)] at le
  exact Nat.not_lt_of_ge le p.2

def Scans (G : Graph) (j y : Nat) := Returns (fun i => G.Edge j i y)

theorem scan_raw (f : G.Forest) (test : ∀ x, x < y → (p x = true ↔ Pass G j y x)) :
    Scans G (j+1) y (greatestBelow? y p) := by
  have result := greatest y p
  have passes := fun i (e : G.Edge (j+1) i y) => (test i e.lt).mpr (edge_pass f e)
  refine ⟨?_,fun i e => result.high i ⟨e.lt,passes i e⟩⟩
  intro i eq
  obtain ⟨l,v⟩ := result.sound i eq
  obtain ⟨a,hit,ia⟩ := pass_above f ((test i l).mp v)
  obtain ⟨z,o,az⟩ := result.high a ⟨hit.lt,passes _ hit⟩
  have zi := Option.some.inj (o.symm.trans eq)
  rwa [show i = a from by omega]

theorem ancestors {next : Nat → Option Nat} (f : G.Forest)
    (correct : ∀ z, z ≤ G.last → Scans G j z (next z))
    (lim : y ≤ G.last) (fuel : y ≤ n) :
    x ∈ ancestorChain next y n ↔ G.Edge j x y := by
  induction n generalizing y with
  | zero =>
    have l : ¬ G.Edge j x y := by intro h; have := h.lt; omega
    simp [ancestorChain,l]
  | succ n ih =>
    have p := correct y lim
    rw [ancestorChain]
    cases e : next y with
    | none =>
      have no : ¬ G.Edge j x y := by
        intro hit
        obtain ⟨_,q,_⟩ := p.high x hit
        rw [e] at q
        contradiction
      simp [no]
    | some a =>
      have ay := p.sound _ e
      have al := ay.lt
      have anew : a ≤ G.last := by omega
      simp only [List.mem_cons,ih anew (by omega)]
      constructor
      · rintro (rfl|xa)
        · exact ay
        exact f.trans xa ay
      intro hit
      obtain ⟨b,q,le⟩ := p.high x hit
      have eq := Option.some.inj (q.symm.trans e)
      rcases Nat.eq_or_lt_of_le (show x ≤ a by omega) with rfl|lt
      · exact .inl rfl
      exact .inr ((f.chain ay lt).mpr hit)

theorem Display.parent (d : Display G h M) (f : G.Forest) (jh : j < h)
    (lim : y ≤ G.last) : Scans G (j+1) y (YesMetaZFC.BMS.parent j M y) := by
  have l : y < M.length := by rw [d.width]; exact Nat.lt_succ_of_le lim
  induction j generalizing y with
  | zero =>
    rw [YesMetaZFC.BMS.parent,if_pos l]
    apply scan_raw f
    intro x xy
    have yl := Nat.le_trans (Nat.le_of_lt xy) lim
    simp only [d.entry yl jh,d.entry lim jh,Pass,f.zero xy lim,true_and,decide_eq_true_eq]
  | succ j ih =>
    rw [YesMetaZFC.BMS.parent,if_pos l]
    apply scan_raw f
    intro x xy
    have yl := Nat.le_trans (Nat.le_of_lt xy) lim
    have prev := ancestors (x := x) (next := YesMetaZFC.BMS.parent j M) f
      (fun z le => ih (by omega) le (by rw [d.width]; omega)) lim (Nat.le_refl _)
    simp only [d.entry yl jh,d.entry lim jh,Pass,Bool.and_eq_true,List.contains_iff_mem,
      prev, decide_eq_true_eq]

theorem Display.ancestor (d : Display G h M) (f : G.Forest) (jh : j < h)
    (lim : y ≤ G.last) : isAncestor M j x y = true ↔ G.Edge (j+1) x y := by
  rw [isAncestor,List.contains_iff_mem]
  exact ancestors f (fun _ => d.parent f jh) lim (Nat.le_refl _)

end FiniteCopy.Matrix
