import TriangleRank
import Z2BM4.Source.Foundation.BMS.WellFoundedness

/-! Bisimulation for strict reachability, including the empty array.
The array side is the actual order used in the Goucher development. -/
namespace FiniteCopy.Triangle
open YesMetaZFC.BMS StabilityFrame

def Corresponds : Option Triangle → GeneratedArray → Prop
  | none, M => M.val.raw = []
  | some A, M => A.view.Forest ∧ Matrix.Exact A.view M.val.raw

variable {X Y : Option Triangle} {M N : GeneratedArray} {A B : Triangle}

theorem raw_descent (d : GeneratedStrictDescent N M) :
    ∃ u, Matrix.play M.val.raw u = N.val.raw ∧ u ≠ [] ∧ M.val.raw ≠ [] := by
  have step {a b : GeneratedArray} (s : GeneratedStep a b) :
      ∃ i, expand b.val.raw i = a.val.raw ∧ b.val.raw ≠ [] := by
    obtain ⟨⟨i,e⟩,ne⟩ := s
    refine ⟨i,by rw [e];rfl,?_⟩
    intro empty
    apply ne
    apply ValidArray.ext
    rw [e,ValidArray.raw_expand,empty]
    rfl
  induction d with
  | single s =>
    obtain ⟨i,e,z⟩ := step s
    exact ⟨[i],e,by simp,z⟩
  | tail d s ih =>
    obtain ⟨i,e,z⟩ := step s
    obtain ⟨u,l,_,_⟩ := ih
    exact ⟨i::u,by rw [Matrix.play_cons,e,l],by simp,z⟩

theorem raw_path (M : GeneratedArray) (u : List Nat) :
    ∃ N : GeneratedArray, N.val.raw = Matrix.play M.val.raw u ∧
      (N = M ∨ GeneratedStrictDescent N M) := by
  induction u generalizing M with
  | nil => exact ⟨M,rfl,.inl rfl⟩
  | cons i u ih =>
    let H : GeneratedArray := ⟨M.val.expand i,.expand M.property i⟩
    obtain ⟨N,e,d⟩ := ih H
    refine ⟨N,e,?_⟩
    by_cases eq : H = M
    · rw [eq] at d;exact d
    have s : GeneratedStep H M := ⟨⟨i,rfl⟩,fun l => eq (Subtype.ext l)⟩
    rcases d with rfl|d
    · exact .inr (.single s)
    exact .inr (.tail d s)

theorem obtain_smaller (M : GeneratedArray) (u : List Nat)
    (d : Matrix.play M.val.raw u ≠ M.val.raw) :
    ∃ N : GeneratedArray, N.val.raw = Matrix.play M.val.raw u ∧ GeneratedStrictDescent N M := by
  obtain ⟨N,e,a|b⟩ := raw_path M u
  · subst N;exact (d e.symm).elim
  exact ⟨N,e,b⟩

theorem Corresponds.forward (r : Corresponds X M) (v : Below Y X) :
    ∃ N, GeneratedStrictDescent N M ∧ Corresponds Y N := by
  cases X with
  | none => exact False.elim v
  | some A =>
    obtain ⟨f,d⟩ := r
    cases Y with
    | none =>
      have z := d.choose_spec.1.erase f
      obtain ⟨N,t,h⟩ := obtain_smaller M _ (show
        Matrix.play M.val.raw (List.replicate (A.view.last+1) 0) ≠ M.val.raw by rw [z];exact d.shows.ne.symm)
      exact ⟨N,h,t.trans z⟩
    | some B =>
      obtain ⟨u,p,ne⟩ := (Graph.shorter_iff f A.height_bound.bound).mp (below_view v)
      have e := d.path f p
      have lt := (Matrix.shows_iff (p.forest f) f e.shows d.shows).mpr (p.strict f ne)
      obtain ⟨N,t,h⟩ := obtain_smaller M u (fun k => by rw [k] at lt;exact lt.irrefl)
      exact ⟨N,h,p.forest f,by rw [t];exact e⟩

theorem Corresponds.backward (r : Corresponds X M) (v : GeneratedStrictDescent N M) :
    ∃ Y, Below Y X ∧ Corresponds Y N := by
  obtain ⟨u,w,ne,l⟩ := raw_descent v
  cases X with
  | none => exact (l r).elim
  | some A =>
    by_cases z : N.val.raw = []
    · exact ⟨none,trivial,z⟩
    obtain ⟨f,d⟩ := r
    obtain ⟨F,t,k,a,b⟩ := d.follow (u:=u) f (by rw [w];exact z)
    have nt : t ≠ [] := by
      intro q
      rw [q,List.length_nil] at b
      exact ne (List.length_eq_zero_iff.mp b.symm)
    obtain ⟨B,p,m⟩ := view_below (A:=A) (F:=F) ⟨t,k.walk,nt⟩
    exact ⟨some B,p,m.initial.forest (k.forest f),by rw [←w]; exact a.change m⟩

end FiniteCopy.Triangle
