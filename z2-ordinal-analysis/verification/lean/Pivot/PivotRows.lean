import PivotTrees

/-! Finite reflection on trees. Row zero is the underlying well-founded
relation. At higher rows all internal edges are preserved and lower rows
are required at the boundary. -/
namespace FiniteCopy.Ranks

abbrev Word := Nat → Level
abbrev Rel := Nat → Level → Level → Prop

def Under (n : Nat) (u : Word) (b : Level) := ∀ i, i < n → u i ◁ b

def Fixes (n : Nat) (u v : Word) (a : Level) := ∀ i, i < n → u i ◁ a → v i = u i

def Internal (h : Nat) (F : Rel) (n : Nat) (u v : Word) :=
  ∀ i, i < n → ∀ j, j < n → ∀ k, k ≤ h → F k (u i) (u j) → F k (v i) (v j)

def Boundary (s : Nat) (F : Rel) (n : Nat) (u v : Word) (b a : Level) :=
  ∀ i, i < n → ∀ k, k < s → F k (u i) b → F k (v i) a

def Moves (h s : Nat) (F : Rel) (a b : Level) :=
  ∀ (n : Nat) (u : Word), Under n u b →
    ∃ v, Under n v a ∧ Fixes n u v a ∧ Internal h F n u v ∧ Boundary s F n u v b a

abbrev Order := Prod.Lex Before (fun i j : Nat => i < j)

theorem order_wf : WellFounded Order :=
  (Prod.lex ⟨Before,before_wf⟩ Nat.lt_wfRel).wf

/-- Every recursive reference is below the endpoint, except for sources
of boundary edges, which are inspected only on strictly earlier rows. -/
def equation (h : Nat) (p : Level × Nat)
    (r : ∀ q, Order q p → Level → Prop) (a : Level) : Prop :=
  let b := p.1
  let s := p.2
  ∃ e : a ◁ b, 0 < s →
    ∀ (n : Nat) (u : Word) (hu : Under n u b),
    ∃ (v : Word) (hv : Under n v a), Fixes n u v a ∧
      (∀ i, i < n → ∀ j, ∀ lj : j < n, ∀ k, k ≤ h →
        r (u j,k) (.left _ _ (hu j lj)) (u i) →
        r (v j,k) (.left _ _ ((hv j lj).trans e)) (v i)) ∧
      (∀ i, i < n → ∀ k, ∀ lk : k < s, r (b,k) (.right _ lk) (u i) →
        r (a,k) (.left _ _ e) (v i))

noncomputable def table (h : Nat) : Level × Nat → Level → Prop :=
  order_wf.fix (C := fun _ => Level → Prop) (equation h)

noncomputable def Row (h : Nat) : Rel := fun s a b => table h (b,s) a

variable {h n i j k s : Nat} {a b c x y z : Level} {u v : Word}

theorem row_iff : Row h s a b ↔ a ◁ b ∧ (0 < s → Moves h s (Row h) a b) := by
  change table h (b,s) a ↔ _
  rw [table,WellFounded.fix_eq]
  constructor <;> rintro ⟨e,q⟩ <;> refine ⟨e,?_⟩ <;> intro pos n u hu
  · obtain ⟨v,hv,p,t,d⟩ := q pos n u hu
    exact ⟨v,hv,p,t,d⟩
  obtain ⟨v,hv,p,t,d⟩ := q pos n u hu
  exact ⟨v,hv,p,t,d⟩

theorem row_zero : Row h 0 a b ↔ a ◁ b :=
  row_iff.trans ⟨fun q => q.1,fun e => ⟨e,fun lt => (Nat.lt_irrefl _ lt).elim⟩⟩

theorem Row.before (r : Row h s a b) : a ◁ b := (row_iff.mp r).1

theorem Row.moves (r : Row h s a b) (pos : 0 < s) :
    Moves h s (Row h) a b := (row_iff.mp r).2 pos

theorem Row.down (r : Row h s a b) (le : j ≤ s) : Row h j a b := by
  refine row_iff.mpr ⟨r.before,?_⟩
  intro pos n u hu
  obtain ⟨v,hv,p,t,d⟩ := r.moves (Nat.lt_of_lt_of_le pos le) n u hu
  exact ⟨v,hv,p,t,fun i li k l => d i li k (Nat.lt_of_lt_of_le l le)⟩

theorem Row.trans (ab : Row h s a b) (bc : Row h s b c) : Row h s a c := by
  refine row_iff.mpr ⟨ab.before.trans bc.before,?_⟩
  intro pos n u hu
  obtain ⟨v,hv,p,t,d⟩ := bc.moves pos n u hu
  obtain ⟨w,hw,q,g,f⟩ := ab.moves pos n v hv
  refine ⟨w,hw,?_,fun i li j lj k l h => g i li j lj k l (t i li j lj k l h),
    fun i li k l h => f i li k l (d i li k l h)⟩
  intro i li ia
  have eq := p i li (ia.trans ab.before)
  rw [q i li (by rw [eq]; exact ia),eq]

theorem Row.restrict (xb : Row h s x b) (xa : x ◁ a) (ab : a ◁ b)
    (lower : ∀ j, j < s → Row h j a b) : Row h s x a := by
  refine row_iff.mpr ⟨xa,?_⟩
  intro pos n u hu
  obtain ⟨v,hv,p,t,d⟩ := xb.moves pos n u (fun i l => (hu i l).trans ab)
  exact ⟨v,hv,p,t,fun i li k l edge => d i li k l (edge.trans (lower k l))⟩

end FiniteCopy.Ranks
