import TriangleGame

/-! Simulation under an arbitrary order preserving injection. -/
namespace FiniteCopy.Graph

def Shorter (G B : Graph) : Prop := ∃ u, B.Walk u G ∧ u ≠ []

variable {G F B A H : Graph} {f : Nat → Nat} {j x y h q r a t n : Nat}
  {u w : List Nat}

theorem Inside.follow (p : G.Inside B f) (endpt : f G.last = B.last)
    (step : G.Free q F) : ∃ A, B.Free q A ∧ F.Subword A := by
  cases step with
  | drop size d =>
    have e : f F.last < B.last := by
      rw [←endpt]
      exact p.order.lt (by omega) (Nat.le_refl _)
    let A := B.truncate (B.last-1)
    have head : A.Initial B := truncate_initial _ (Nat.sub_le _ _)
    refine ⟨A,.drop (show B.last-1+1=B.last by omega) head,f,
      ⟨p.order.smaller d.length,show f F.last ≤ B.last-1 by omega,?_⟩⟩
    intro j x y edge
    have z := p.order.le edge.le_last d.length
    exact (head.agree j _ _ (show f y ≤ B.last-1 by omega)).mpr
      (p.keep ((d.agree j x y edge.le_last).mp edge))
  | copy pos hit dig size same =>
    rename_i a r
    let n := B.last + (B.last - f a)*q - 1
    have v : B.Edge r (f a) B.last := by rw [←endpt]; exact p.keep hit
    have eq : n+1=B.last+(B.last-f a)*q := by have := v.lt;unfold n;omega
    exact ⟨B.copy (f a) r n,.copy pos v dig eq (.refl _),_,
      same.initial.inside.trans (p.copy endpt hit.lt size eq r)⟩

theorem Inside.simulate (p : G.Inside B f) (step : G.Free q F) :
    ∃ A, B.Walk (List.replicate (B.last-f G.last) 0 ++ [q]) A ∧ F.Subword A := by
  have de := truncations B (B.last-f G.last) (f G.last)
  rw [Nat.add_sub_of_le p.lim] at de
  obtain ⟨A,d,h⟩ := p.trim.follow rfl step
  exact ⟨A,de.walk.append (.cons d (.nil _)),h⟩

theorem Subword.simulate (p : G.Subword B) (l : F.Shorter G) :
    ∃ A, A.Shorter B ∧ F.Subword A := by
  obtain ⟨u,path,ne⟩ := l
  induction path generalizing B with
  | nil => contradiction
  | @cons G F H q u d path ih =>
    obtain ⟨f,r⟩ := p
    obtain ⟨M,w,v⟩ := r.simulate d
    have nz : List.replicate (B.last-f G.last) 0 ++ [q] ≠ [] := by simp
    cases u with
    | nil =>
      cases path
      exact ⟨_,⟨_,w,nz⟩,v⟩
    | cons =>
      obtain ⟨A,⟨z,l,_⟩,j⟩ := ih v (by simp)
      exact ⟨_,⟨_,w.append l,by simp⟩,j⟩

theorem Subword.acc (p : G.Subword B) (ac : Acc Shorter B) : Acc Shorter G := by
  induction ac generalizing G with
  | intro B _ ih =>
    refine Acc.intro G ?_
    intro F step
    obtain ⟨A,d,s⟩ := p.simulate step
    exact ih _ d s

theorem Free.shorter (s : G.Free q F) : F.Shorter G :=
  ⟨[q],Walk.cons s (.nil _),by simp⟩

theorem Shorter.thenWalk (s : G.Shorter B) (p : G.Walk u F) : F.Shorter B := by
  obtain ⟨v,w,z⟩ := s
  exact ⟨_,w.append p,by simp [z]⟩

theorem Shorter.trans (l : G.Shorter B) (m : F.Shorter G) : F.Shorter B :=
  l.thenWalk m.choose_spec.1

end FiniteCopy.Graph
