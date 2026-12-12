import PivotGeometry

/-! The strict decrease of the depth word at an arbitrary pivot. -/
namespace FiniteCopy.Graph

variable {G F : Graph} {a b c x y j r t u n : Nat}

/-- The number of incoming sources strictly before n. -/
def tally (G : Graph) (j y : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => G.tally j y n + if G.Edge j n y then 1 else 0

def depth (G : Graph) (j y : Nat) : Nat := G.tally j y y

theorem tally_le (G : Graph) (j y n : Nat) : G.tally j y n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [tally]
    split <;> omega

theorem depth_le (G : Graph) (j y : Nat) : G.depth j y ≤ y := G.tally_le _ _ _

theorem tally_mono (h : ∀ z, z < n → G.Edge j z x → F.Edge j z y) :
    G.tally j x n ≤ F.tally j y n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have q := ih (fun z l => h z (by omega))
    have i := h n (by omega)
    rw [tally, tally]
    split <;> split <;> first | omega | exact (‹¬ F.Edge j n y› (i ‹G.Edge j n x›)).elim

theorem tally_lt (h : ∀ z, z < n → G.Edge j z x → F.Edge j z y)
    (an : a < n) (miss : ¬G.Edge j a x) (hit : F.Edge j a y) :
    G.tally j x n < F.tally j y n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have le := fun z (l : z < n) => h z (by omega)
    have i := h n (by omega)
    rw [tally, tally]
    by_cases e : a = n
    · subst n
      rw [if_pos hit, if_neg miss]
      have q := tally_mono le
      omega
    have q := ih le (by omega)
    split <;> split <;> first | omega | exact (‹¬ F.Edge j n y› (i ‹G.Edge j n x›)).elim

theorem depth_eq (h : ∀ x, G.Edge j x y ↔ F.Edge j x y) :
    G.depth j y = F.depth j y :=
  Nat.le_antisymm (tally_mono (fun z _ => (h z).mp)) (tally_mono (fun z _ => (h z).mpr))

theorem copy_head (ab : a < G.last) (bt : G.last ≤ t) :
    (G.copy a r t).Edge j x G.last ↔
      if x < a then G.Edge j x a else j < r ∧ G.Edge j x G.last := by
  have ha : old a G.last G.last = a := by
    simpa only [head_zero] using head_old ab 0
  by_cases xa : x < a
  · rw [copy_local (local_of_lt xa), ha, old_fixed ab (Nat.lt_trans xa ab), if_pos xa]
    exact ⟨fun h => h.2.2, fun h => ⟨Nat.lt_trans xa ab, bt, h⟩⟩
  rw [if_neg xa]
  by_cases xb : x < G.last
  · have hb : block a G.last G.last = 1 := by
      simpa only [head_zero] using head_block ab 0
    have loc : ¬ Local a G.last x G.last := by
      unfold Local
      rw [block_zero ab xb, hb]
      omega
    rw [copy_cross loc, old_fixed ab xb, ha]
    exact ⟨fun h => ⟨h.2.2.1, h.2.2.2.1⟩,
      fun h => ⟨xb, bt, h.1, h.2, Or.inl rfl⟩⟩
  exact ⟨fun h => (xb h.lt).elim, fun h => (xb h.2.lt).elim⟩

theorem Forest.copy_below (f : G.Forest) (pivot : G.Edge r a G.last)
    (bt : G.last ≤ t) (jr : j < r) :
    (G.copy a r t).Edge j x G.last ↔ G.Edge j x G.last := by
  rw [copy_head pivot.lt bt]
  split
  · next xa => exact f.chain (f.down (Nat.le_of_lt jr) pivot) xa
  exact and_iff_right jr

theorem copy_above (ab : a < G.last) (bt : G.last ≤ t) (rj : r ≤ j) :
    (G.copy a r t).Edge j x G.last ↔ G.Edge j x a := by
  rw [copy_head ab bt]
  split
  · exact Iff.rfl
  next xa => exact ⟨fun h => (Nat.not_lt_of_ge rj h.1).elim, fun h => (xa h.lt).elim⟩

theorem Forest.depth_drop (f : G.Forest) (pivot : G.Edge r a G.last) (bt : G.last ≤ t) :
    (G.copy a r t).depth r G.last < G.depth r G.last := by
  have h : ∀ z, (G.copy a r t).Edge r z G.last ↔ G.Edge r z a :=
    fun _ => copy_above pivot.lt bt (Nat.le_refl r)
  refine tally_lt (fun z _ e => f.trans ((h z).mp e) pivot) pivot.lt ?_ pivot
  exact fun e => Nat.lt_irrefl a ((h a).mp e).lt

/-- The lexicographic comparison of two nonempty words, starting with the
lowest color. The auxiliary column-order row can never distinguish a column. -/
def Below (G F : Graph) : Prop :=
  ∃ c, c ≤ F.last ∧ (∀ y, y < c → y ≤ G.last ∧ ∀ j, G.depth j y = F.depth j y) ∧
   (G.last < c ∨ (c ≤ G.last ∧ ∃ r, (∀ j, j < r → G.depth j c = F.depth j c) ∧
                                        G.depth r c < F.depth r c))

theorem Below.irrefl (h : G.Below G) : False := by
  obtain ⟨_, cle, _, end'|⟨_, _, _, lt⟩⟩ := h <;> omega

theorem Below.trans {H : Graph} (g : G.Below F) (f : F.Below H) : G.Below H := by
  obtain ⟨c, cf, gp, ge⟩ := g
  obtain ⟨b, bh, fp, fe⟩ := f
  rcases Nat.lt_trichotomy c b with lt|rfl|lt
  · have ef := fp c lt
    refine ⟨c, by omega, fun y l => ⟨(gp y l).1, fun j =>
      ((gp y l).2 j).trans ((fp y (by omega)).2 j)⟩, ?_⟩
    rcases ge with fin|⟨cg, r, eq, drop⟩
    · exact Or.inl fin
    exact Or.inr ⟨cg, r, fun j l => (eq j l).trans (ef.2 j), by rwa [← ef.2 r]⟩
  · refine ⟨c, bh, fun y l =>
      ⟨(gp y l).1, fun j => ((gp y l).2 j).trans ((fp y l).2 j)⟩, ?_⟩
    rcases ge with fin|⟨cg, r, eq, drop⟩
    · exact Or.inl fin
    rcases fe with fin|⟨_, s, eq', drop'⟩
    · omega
    refine Or.inr ⟨cg, min r s, fun j h => (eq j (by omega)).trans (eq' j (by omega)), ?_⟩
    rcases Nat.lt_trichotomy r s with lr|rfl|ls
    · rw [Nat.min_eq_left (Nat.le_of_lt lr), ← eq' r lr]
      exact drop
    · rw [Nat.min_self]
      exact Nat.lt_trans drop drop'
    rw [Nat.min_eq_right (Nat.le_of_lt ls), eq s ls]
    exact drop'
  have eg := gp b lt
  refine ⟨b, bh, fun y l => ⟨(gp y (by omega)).1, fun j =>
    ((gp y (by omega)).2 j).trans ((fp y l).2 j)⟩, ?_⟩
  rcases fe with fin|⟨_, r, eq, drop⟩
  · omega
  exact Or.inr ⟨eg.1, r, fun j l => (eg.2 j).trans (eq j l), by rwa [eg.2 r]⟩

theorem Forest.copy_below_word (f : G.Forest) (pivot : G.Edge r a G.last) (bt : G.last ≤ t) :
    (G.copy a r t).Below G := by
  refine ⟨G.last, Nat.le_refl _, ?_, Or.inr ⟨bt, r, ?_, f.depth_drop pivot bt⟩⟩
  · intro y yb
    have yt := Nat.le_trans (Nat.le_of_lt yb) bt
    exact ⟨yt, fun _ => depth_eq (fun _ => copy_prefix pivot.lt yt yb)⟩
  exact fun _ lt => depth_eq (fun _ => f.copy_below pivot bt lt)

end FiniteCopy.Graph
