import TriangleForest
import PivotClock

/-! Exact linear time bounds for the unrestricted game. Each nonempty
prefix can take one more step, counting the deletion of the last vertex. -/
namespace FiniteCopy
open Graph

def Cap (G : Graph) (x t : Nat) :=
  ∀ u F, G.Walk u F → Fits x u → u.length < t

variable {G F B : Graph} {x y t q h b n : Nat} {u v : List Nat}

theorem Cap.safe (c : Cap G x t) : Safe G x t :=
  fun u F path l => c u F path.walk l

theorem Safe.cap (d : Safe G x t) (f : G.Forest) (ht : G.Height h) : Cap G x t := by
  intro u F path l
  induction path generalizing x t with
  | nil => exact d.pos
  | @cons G A B i u s _ ih =>
    obtain ⟨v,p,ne,k⟩ := s.nativePath f ht
    rw [Fits] at l
    have b := d.path p (k.fits.higher l.1) ne
    have e := ih b (p.forest f) (p.height ht) l.2
    rw [List.length_cons]
    omega

theorem Cap.travel (c : Cap G x t) (w : G.Walk u F) (l : Fits x u) :
    Cap F (x+u.length) (t-u.length) := by
  intro z A d k
  have s := c _ A (w.append d) (l.append k)
  rw [List.length_append] at s
  omega

theorem Cap.relax (c : Cap G x t) (a : y ≤ x) (l : t ≤ n) : Cap G y n :=
  fun u F d k => Nat.lt_of_lt_of_le (c u F d (k.higher a)) l

theorem Cap.path (c : Cap G x t) (w : G.Walk u F) (l : Fits x u) (ne : u ≠ []) :
    Cap F (x+1) (t-1) := by
  have := List.length_pos_iff.mpr ne
  exact (c.travel w l).relax (by omega) (by omega)

theorem Cap.subword (c : Cap B x t) (m : G.Subword B) : Cap G x t := by
  intro u F p fit
  induction p generalizing x t B with
  | nil => exact c.safe.pos
  | @cons G A F i u d _ ih =>
    obtain ⟨f,k⟩ := m
    obtain ⟨M,w,r⟩ := k.simulate d
    rw [Fits] at fit
    have v : Within x (List.replicate (B.last-f G.last) 0 ++ [i]) := by
      intro j l
      simp only [List.mem_append,List.mem_replicate,List.mem_cons,List.not_mem_nil,
        or_false] at l
      omega
    have a := ih (c.path w v.fits (by simp)) r fit.2
    rw [List.length_cons]
    omega

theorem Cap.attained (c : Cap G x t) (least : ∀ i, Cap G x i → t ≤ i) :
    ∃ u F, G.Walk u F ∧ Fits x u ∧ u.length+1=t ∧ F.last=0 := by
  have pos := c.safe.pos
  have fail : ¬ Cap G x (t-1) := fun r => by have := least _ r; omega
  have witness : ∃ u F, G.Walk u F ∧ Fits x u ∧ t-1 ≤ u.length := by
    apply Classical.byContradiction
    intro no
    exact fail (fun z A w l => Nat.lt_of_not_ge fun b => no ⟨z,A,w,l,b⟩)
  obtain ⟨u,F,w,l,r⟩ := witness
  have top := c u F w l
  refine ⟨u,F,w,l,by omega,?_⟩
  apply Nat.eq_zero_of_not_pos
  intro positive
  have d : F.Free 0 (F.truncate (F.last-1)) :=
    .drop (show F.last-1+1=F.last by omega) (truncate_initial _ (Nat.sub_le _ _))
  have k := c _ _ (w.append (.cons d (.nil _))) (l.append
    (show Fits (x+u.length) [0] from ⟨Nat.zero_le _,trivial⟩))
  rw [List.length_append] at k
  change u.length+1<t at k
  omega

theorem free_iff (f : G.Forest) (b : G.Height h) (v : Matrix.Exact G M) :
    Cap G x t ↔ Matrix.play M (linear x t) = [] :=
  ⟨fun c => c.safe.empty f v,fun z => (greedy_budget f v (Same.refl _).initial z).cap f b⟩

end FiniteCopy
