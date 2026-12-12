import PivotPrefixes
import PivotDescent

/-! Unconditional external well-foundedness of strict comparison on
generated graphs. Native path, lexicographic and proof consequences. -/
namespace FiniteCopy
open Ranks

namespace Graph

variable {G F A B : Graph} {h k : Nat} {p : List Nat} {u : Word}

def Generated (G : Graph) := ∃ h, G.GeneratedAt h

def Earlier (A B : Graph) := A.Generated ∧ B.Generated ∧ A.Below B

theorem seed_higher (le : h ≤ k) : (seed h).GeneratedAt k := by
  induction le with
  | refl => exact ⟨[],.nil _⟩
  | @step k _ ih => exact (GeneratedAt.step
      (show (seed k).GeneratedAt (k+1) from ⟨[1],seed_path k (by decide)⟩)
      ih.choose_spec)

theorem GeneratedAt.higher (p : G.GeneratedAt h) (le : h ≤ k) : G.GeneratedAt k :=
  (seed_higher le).step p.choose_spec

theorem GeneratedAt.forest (p : G.GeneratedAt h) : G.Forest :=
  p.choose_spec.forest (clique_forest _ _)

theorem GeneratedAt.height (p : G.GeneratedAt h) : G.Height h :=
  p.choose_spec.height (clique_height _ _)

theorem Generated.forest (p : G.Generated) : G.Forest := p.choose_spec.forest

theorem Generated.compare (a : A.Generated) (b : B.Generated) : A.Related B :=
  (a.choose_spec.higher (Nat.le_max_left _ b.choose)).choose_spec.compare
    (b.choose_spec.higher (Nat.le_max_right a.choose _)).choose_spec

theorem Generated.compare_iff (a : A.Generated) (b : B.Generated) :
    A.Below B ↔ B.Reaches A := by
  refine ⟨fun lt => ?_,fun p => p.below b.forest⟩
  rcases a.compare b with same|p|q
  · exact (same.not_below lt).elim
  · exact (lt.trans (p.below a.forest)).irrefl.elim
  exact q

theorem Generated.trichotomy (a : A.Generated) (b : B.Generated) :
    A.Below B ∨ A.Same B ∨ B.Below A := by
  rcases a.compare b with same|p|q
  · exact .inr (.inl same)
  · exact .inr (.inr (p.below a.forest))
  exact .inl (q.below b.forest)

theorem Path.adorn (p : G.Path p F) (g : Adorn h G u) :
    ∃ v, Adorn h F v ∧ (v F.last = u G.last ∨ v F.last ◁ u G.last) := by
  induction p generalizing u with
  | nil => exact ⟨u,g,.inl rfl⟩
  | cons step _ ih =>
    obtain ⟨v,d,e⟩ := g.native step
    obtain ⟨w,q,eq|lt⟩ := ih d
    · exact ⟨w,q,.inr (by rw [eq]; exact e)⟩
    exact ⟨w,q,.inr (lt.trans e)⟩

theorem Reaches.smaller (p : G.Reaches F) (g : Adorn h G u) :
    ∃ v, Adorn h F v ∧ v F.last ◁ u G.last := by
  obtain ⟨_,q,ne⟩ := p
  cases q with
  | nil => contradiction
  | cons step rest =>
    obtain ⟨v,d,e⟩ := g.native step
    obtain ⟨w,q,eq|lt⟩ := rest.adorn d
    · exact ⟨w,q,by rw [eq]; exact e⟩
    exact ⟨w,q,lt.trans e⟩

theorem GeneratedAt.adorn (p : G.GeneratedAt h) : ∃ u, Adorn h G u := by
  obtain ⟨v,d⟩ := seed_rep h
  obtain ⟨w,a,_⟩ := p.choose_spec.adorn d
  exact ⟨w,a⟩

theorem acc_adorn (d : Adorn h G u) : Acc Earlier G := by
  suffices ∀ l : Level, ∀ A : Graph, ∀ w : Word, Adorn h A w → w A.last = l → Acc Earlier A
    from this _ G u d rfl
  intro l
  induction l using before_wf.induction with
  | h l ih =>
    intro A w ha e
    refine .intro _ ?_
    rintro B ⟨gb,ga,lt⟩
    obtain ⟨v,hv,drop⟩ := ((gb.compare_iff ga).mp lt).smaller ha
    exact ih _ (by rw [←e]; exact drop) B v hv rfl

/-- The order is taken modulo 'Same'. Unused bits can yield different
raw graph data with identical finite columns. -/
theorem generated_wf : WellFounded Earlier := by
  constructor
  intro G
  by_cases e : G.Generated
  · exact acc_adorn e.choose_spec.adorn.choose_spec
  exact .intro _ (fun _ q => (e q.2.1).elim)

end Graph

theorem section_wf (h : Nat) : SectionWF h := by
  have inc : ∀ {A B}, ConeLt h A B → Graph.Earlier A B :=
    fun e => ⟨⟨h,e.1.2.2⟩,⟨h,e.2.1.2.2⟩,e.2.2⟩
  exact Subrelation.wf (fun e => inc e) Graph.generated_wf

theorem proof_no_branch {R : Arithmetic} {p : Proof} {e : Nat}
    (ok : p.accepts R (question e) = true) (a : Nat → Nat) : ¬ Branch R.lang e a :=
  Proof.excludes ok (section_wf _) a

theorem consistency_from_branch {R : Arithmetic} {e : Nat} {a : Nat → Nat}
    (branch : Branch R.lang e a) (p : Proof) : p.accepts R [] ≠ true :=
  proof_consistency (section_wf _) branch

end FiniteCopy
