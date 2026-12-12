import PivotArrays

/-! Well-order of the exact generated BM4 arrays, including the empty
array. Strict descent is equivalent to padded lexicographic comparison. -/
namespace FiniteCopy.Matrix
open Graph YesMetaZFC.BMS

def Earlier (M N : BMSArray) := Generated M ∧ Generated N ∧ Lex M N

def Descends (M N : BMSArray) := M ≠ N ∧ ∃ ds, play N ds = M

variable {G F : Graph} {M N K : BMSArray}

theorem Generated.compare (m : Generated M) (n : Generated N) :
    Lex M N ↔ Descends M N := by
  constructor
  · intro lt
    refine ⟨by rintro rfl; exact lt.irrefl,?_⟩
    obtain ⟨B,b,e⟩ := n.model lt.right
    by_cases zero : M = []
    · rw [zero]
      exact ⟨_,e.choose_spec.1.erase b.forest⟩
    obtain ⟨A,a,d⟩ := m.model zero
    have drop := (shows_iff a.forest b.forest d.shows e.shows).mp lt
    obtain ⟨ds,path,_⟩ := (a.compare_iff b).mp drop
    exact ⟨ds,(e.path b.forest path).unique d⟩
  rintro ⟨ne,ds,rfl⟩
  have nz : N ≠ [] := by rintro rfl; exact ne (play_nil _)
  by_cases zero : play N ds = []
  · rw [zero]; exact Lex.empty _ nz
  obtain ⟨B,b,e⟩ := n.model nz
  obtain ⟨A,u,p,d,len⟩ := e.follow b.forest zero
  have un : u ≠ [] := by
    intro eq
    rw [eq,List.length_nil] at len
    have := List.length_eq_zero_iff.mp len.symm
    subst ds
    exact ne rfl
  exact (shows_iff (p.forest b.forest) b.forest d.shows e.shows).mpr (p.strict b.forest un)

theorem Generated.trichotomy (m : Generated M) (n : Generated N) :
    Lex M N ∨ M = N ∨ Lex N M := by
  by_cases z : M = []
  · subst M
    by_cases q : N = []
    · exact .inr (.inl q.symm)
    exact .inl (Lex.empty _ q)
  by_cases q : N = []
  · subst N
    exact .inr (.inr (Lex.empty _ z))
  obtain ⟨A,a,d⟩ := m.model z
  obtain ⟨B,b,e⟩ := n.model q
  rcases a.trichotomy b with l|eq|l
  · exact .inl ((shows_iff a.forest b.forest d.shows e.shows).mpr l)
  · exact .inr (.inl (d.unique (e.change eq)))
  exact .inr (.inr ((shows_iff b.forest a.forest e.shows d.shows).mpr l))

theorem Earlier.trans (a : Earlier M N) (b : Earlier N K) : Earlier M K := by
  refine ⟨a.1,b.2.1,?_⟩
  by_cases z : M = []
  · rw [z]; exact Lex.empty _ b.2.2.right
  obtain ⟨A,f,p⟩ := a.1.model z
  obtain ⟨B,g,q⟩ := b.1.model a.2.2.right
  obtain ⟨C,h,r⟩ := b.2.1.model b.2.2.right
  exact (shows_iff f.forest h.forest p.shows r.shows).mpr
    (((shows_iff f.forest g.forest p.shows q.shows).mp a.2.2).trans
     ((shows_iff g.forest h.forest q.shows r.shows).mp b.2.2))

theorem empty_acc : Acc Earlier [] := .intro _ (fun _ x => (x.2.2.right rfl).elim)

theorem Exact.acc (g : G.Generated) (d : Exact G M) : Acc Earlier M := by
  induction G using Graph.generated_wf.induction generalizing M with
  | h G ih =>
    refine .intro _ ?_
    intro N e
    by_cases z : N = []
    · rw [z]; exact empty_acc
    obtain ⟨A,a,b⟩ := e.1.model z
    exact ih A ⟨a,g,(shows_iff a.forest g.forest b.shows d.shows).mp e.2.2⟩ a b

theorem wellFounded : WellFounded Earlier := by
  constructor
  intro M
  by_cases e : Generated M
  · by_cases z : M = []
    · rw [z]; exact empty_acc
    obtain ⟨_,g,d⟩ := e.model z
    exact d.acc g
  exact .intro _ fun _ p => (e p.2.1).elim

theorem descent_wf : WellFounded (fun a b : {M // Generated M} => Descends a.val b.val) := by
  have sub : ∀ {a b : {M // Generated M}}, Descends a.val b.val → Earlier a.val b.val :=
    fun {a b} e => ⟨a.property,b.property,(a.property.compare b.property).mpr e⟩
  exact Subrelation.wf (fun e => sub e)
    (InvImage.wf (fun a : {M // Generated M} => a.val) wellFounded)

end FiniteCopy.Matrix
