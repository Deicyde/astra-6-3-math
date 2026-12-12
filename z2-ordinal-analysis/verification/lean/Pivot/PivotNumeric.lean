import PivotEncoding

/-! A numerical evaluator and its agreement with the literal upstream
BM4 expansion, including deletion, trimming and the empty word. -/
namespace FiniteCopy.Numeric
open Graph Matrix YesMetaZFC.BMS

def near (G : Graph) (j : Nat) :=
  scan (fun x => G.Edge j x G.last) G.last

def row (G : Graph) (h : Nat) :=
  scan (fun j => G.Edge j (near G j) G.last) h

def axis (G : Graph) (h : Nat) := near G (row G h)

def expandible (G : Graph) (i : Nat) := 0 < i ∧ G.Edge 1 (near G 1) G.last

instance (G : Graph) (i : Nat) : Decidable (expandible G i) := by
  unfold expandible; infer_instance

def change (G : Graph) (h i : Nat) :=
  let a := axis G h
  if expandible G i then G.copy a (row G h) (G.last+(G.last-a)*i-1)
  else G.truncate (G.last-1)

def step (h q i : Nat) :=
  if q = 0 ∨ lastAt q = 0 then 0 else pack h (change (read h q) h i)

def run (h x : Nat) : Nat → Nat
  | 0 => pack h (Graph.seed h)
  | t+1 => step h (run h x t) (x+t)

variable {G : Graph} {M : BMSArray} {h x y j i a q t : Nat}

theorem near_spec (e : G.Edge j x G.last) :
    G.Edge j (near G j) G.last ∧ x ≤ near G j :=
  scan_spec (P := fun u => G.Edge j u G.last) (Nat.le_of_lt e.lt) e

theorem row_spec (b : G.Height h) (e : G.Edge j x G.last) :
    G.Edge (row G h) (axis G h) G.last ∧ j ≤ row G h :=
  scan_spec (P := fun r => G.Edge r (near G r) G.last) (b e) (near_spec e).1

theorem axis_top (b : G.Height h) (e : G.Edge 1 x G.last) :
    G.Top (axis G h) (row G h) :=
  ⟨(row_spec b e).2,(row_spec b e).1,fun _ _ q => (row_spec b q).2,fun _ q => (near_spec q).2⟩

theorem change_correct (gf : G.Forest) (b : G.Height h) (d : Exact G M) (p : 0 < G.last)
    (i : Nat) :
    (change G h i).Forest ∧ (change G h i).Height h ∧ Exact (change G h i) (expand M i) := by
  unfold change
  dsimp only
  split
  · next a =>
      have s : G.Native i (G.copy (axis G h) (row G h) (G.last+(G.last-axis G h)*i-1)) :=
        .expand (axis_top b a.2) a.1 (by dsimp [copy];omega) (.refl _)
      exact ⟨s.forest gf,s.height b,d.choose_spec.1.native_exact gf s⟩
  next a =>
    have s : G.Native 0 (G.truncate (G.last-1)) :=
      .delete (by dsimp [truncate]; omega) (truncate_initial _ (Nat.sub_le _ _))
    have eq : expand M i = expand M 0 := by
      rcases Nat.eq_zero_or_pos i with z|l
      · rw [z]
      have no : ¬∃ x, G.Edge 1 x G.last := by
        rintro ⟨x,e⟩
        exact a ⟨l,(near_spec e).1⟩
      rw [expand,expand,d.choose_spec.1.none gf no,d.choose_spec.1.none gf no]
    rw [eq]
    exact ⟨s.forest gf,s.height b,d.choose_spec.1.native_exact gf s⟩

def Represents (h q : Nat) (M : BMSArray) :=
  (q = 0 ∧ M = []) ∨ (0 < q ∧ (read h q).Forest ∧ (read h q).Height h ∧ Exact (read h q) M)

theorem Represents.pack (g : G.Forest) (b : G.Height h) (d : Exact G M) :
    Represents h (Numeric.pack h G) M :=
  let a := read_pack b
  .inr ⟨pack_pos _ _,a.initial.forest g,a.initial.height b,d.change a⟩

theorem Represents.advance (s : Represents h q M) (i : Nat) :
    Represents h (step h q i) (expand M i) := by
  rcases s with ⟨rfl,rfl⟩|⟨p,f,b,d⟩
  · exact .inl ⟨rfl,rfl⟩
  rcases Nat.eq_zero_or_pos (lastAt q) with z|l
  · rw [step,if_pos (.inr z)]
    exact .inl ⟨rfl,d.choose_spec.1.last f z _⟩
  rw [step,if_neg (by omega)]
  obtain ⟨a,b',e⟩ := change_correct f b d l i
  exact .pack a b' e

theorem Represents.empty (s : Represents h q M) : q = 0 ↔ M = [] := by
  rcases s with ⟨rfl,rfl⟩|⟨p,_,_,d⟩
  · exact iff_of_true rfl rfl
  exact iff_of_false (Nat.ne_of_gt p) d.shows.ne

theorem correct (h x t : Nat) :
    Represents h (run h x t) (play (YesMetaZFC.BMS.seed h) (linear x t)) := by
  induction t with
  | zero => exact .pack (clique_forest _ _) (clique_height _ _) (Exact.seed _)
  | succ t ih =>
    rw [run,linear_snoc,play_append]
    exact ih.advance _

theorem empty_iff (h x t : Nat) : run h x t = 0 ↔ EmptyAt h x t := (correct h x t).empty

end FiniteCopy.Numeric
