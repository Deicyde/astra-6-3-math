import TriangleDecode
import TriangleMax

/-! Unconditional theorems about arbitrary finite integer triangles.
The extra empty state is included in the strict reachability relation. -/
namespace FiniteCopy.Triangle

def Below : Option Triangle → Option Triangle → Prop
  | _, none => False
  | none, some _ => True
  | some B, some A => ∃ u, A.Play u B ∧ u ≠ []

variable {A B C : Triangle} {G F : Graph} {x y t a q h b : Nat} {u : List Nat}
  {f : Nat → Nat}

theorem below_view (d : Below (some B) (some A)) : B.view.Shorter A.view :=
  ⟨_,d.choose_spec.1.walk,d.choose_spec.2⟩

theorem view_below (d : F.Shorter A.view) : ∃ B, Below (some B) (some A) ∧ B.view.Same F := by
  obtain ⟨w,p,n⟩ := d
  obtain ⟨B,s,k⟩ := decode_walk (.refl A.view) p
  exact ⟨_,⟨_,s,n⟩,k⟩

theorem below_empty : Acc Below none := .intro _ (fun _ e => False.elim e)

theorem below_of_acc (v : A.view.Same G) (c : Acc Graph.Shorter G) : Acc Below (some A) := by
  have lo := Graph.Subword.acc (G:=A.view) ⟨_,v.initial.inside⟩ c
  clear v c
  suffices ∀ H, Acc Graph.Shorter H → ∀ D : Triangle, D.view = H → Acc Below (some D)
    from this _ lo _ rfl
  intro H h
  induction h with
  | intro H _ ih =>
    intro D e
    refine .intro _ ?_
    rintro (_|X) m
    · exact below_empty
    exact ih X.view (e ▸ below_view m) X rfl

theorem wellFounded : WellFounded Below := by
  constructor
  rintro (_|A)
  · exact below_empty
  exact below_of_acc (.refl _) A.height_bound.bound.free

theorem FitsIn.simulate (i : A.FitsIn B f) (d : Below (some C) (some A)) :
    ∃ D g, Below (some D) (some B) ∧ C.FitsIn D g := by
  obtain ⟨F,p,g,h⟩ := Graph.Subword.simulate (B:=B.view) ⟨_,i.inside⟩ (below_view d)
  obtain ⟨D,l,v⟩ := view_below p
  exact ⟨D,_,l,fitsIn (h.trans v.symm.initial.inside)⟩

theorem AtLeast.lower (d : A.AtLeast h) : ∃ g, (uniform h 1).FitsIn A g := by
  obtain ⟨g,j⟩ := d.fits
  exact ⟨g,fitsIn j⟩

theorem Height.upper (d : A.Height h) (l : A.last ≤ b) : A.FitsIn (uniform h b) id :=
  fitsIn (d.bound.clique l)

theorem Move.height (d : A.Move q B) : B.height ≤ A.height :=
  height_iff.mpr (view_height (d.free.height A.height_bound.bound))

theorem Play.longest (l : A.Height h) (w : A.last ≤ b) (p : A.Play u C) (k : Fits x u) :
    u.length+1 ≤ widthTime h b x := width_bound l.bound w p.walk k

theorem realizes (h b x : Nat) :
    ∃ u C, (uniform h b).Play u C ∧ Fits x u ∧ u.length+1=widthTime h b x ∧ C.last=0 := by
  obtain ⟨u,F,p,d,e,v⟩ := width_attained h b x
  obtain ⟨C,m,z⟩ := decode_walk (A:=uniform h b) (.refl _) p
  exact ⟨_,C,m,d,e,z.last.trans v⟩

theorem maximum_iff :
    widthTime h b x ≤ t ↔ ∀ A : Triangle, A.Height h → A.last ≤ b →
      ∀ u C, A.Play u C → Fits x u → u.length+1 ≤ t := by
  constructor
  · exact fun a _ l w _ _ p k => Nat.le_trans (Play.longest l w p k) a
  intro all
  obtain ⟨u,C,m,z,v,_⟩ := realizes h b x
  rw [←v]
  exact all _ (fun _ _ _ _ => Nat.le_refl _) (Nat.le_refl _) _ _ m z

theorem duration_iff_maximum :
    duration (h+1) x ≤ t+1 ↔ ∀ A : Triangle, A.Height h → A.last ≤ x →
      ∀ u C, A.Play u C → Fits (x+1) u → u.length+1 ≤ t := by
  rw [width_seed,Nat.succ_le_succ_iff,maximum_iff]

end FiniteCopy.Triangle
