import PivotScale

/-! A private star to the right of every vertex. The last star is spent
before copying. Every vertex copied from the old block then still has
its entire private star, which is copied along with it. -/
namespace FiniteCopy
open Graph

structure Layout (k : Nat) (G B : Graph) : Prop where
  last : B.last = cap (k+2) G.last
  heads : ∀ ⦃j x y⦄, G.Edge j x y → B.Edge j ((k+2)*x) ((k+2)*y)
  stars : ∀ i, i ≤ G.last → Star B ((k+2)*i) k

def front (k : Nat) (G B : Graph) := B.truncate ((k+2)*G.last)

variable {G B : Graph} {k i j x y h t : Nat} {A : Action}

theorem pad_size (k m : Nat) : cap (k+2) m = (k+2)*m+1+k := by rw [cap]; omega

theorem Layout.clique (p : 0 < h) (k m : Nat) :
    Layout k (Graph.clique h m) (Graph.clique h (cap (k+2) m)) := by
  refine ⟨rfl,?_,?_⟩
  · intro j x y e
    obtain ⟨lt,le,l⟩ := clique_edge.mp e
    exact clique_edge.mpr
      ⟨Nat.mul_lt_mul_of_pos_left lt (by omega),cap_ge _ le,l⟩
  intro i l j lt
  rw [clique_edge]
  change i ≤ m at l
  have ub := cap_near l (by omega : j+2 < k+2)
  exact ⟨by omega,by omega,p⟩

theorem Layout.sub (d : Layout k G B) : (front k G B).Initial B :=
  truncate_initial _ (by rw [d.last]; exact cap_ge _ (Nat.le_refl _))

theorem Layout.head (d : Layout k G B) (e : G.Edge j x y) :
    (front k G B).Edge j ((k+2)*x) ((k+2)*y) :=
  (d.sub.agree _ _ _ (Nat.mul_le_mul_left _ e.le_last)).mpr (d.heads e)

theorem Layout.valid (d : Layout k G B) (q : A.Valid G) :
    (A.dilate (k+2)).Valid (front k G B) :=
  q.dilate (by omega) rfl (d.head q.pivot)

theorem Layout.copy_heads (d : Layout k G B) (q : A.Valid G)
    (edge : (A.result G).Edge j x y) :
    ((A.dilate (k+2)).result (front k G B)).Edge j ((k+2)*x) ((k+2)*y) := by
  let s := k+2
  let U := front k G B
  have p : 0 < s := by unfold s; omega
  have len : U.last = s*G.last := rfl
  have ab := q.pivot.lt
  have xy := edge.lt
  have lt := Nat.mul_lt_mul_of_pos_left xy p
  have le := cap_ge s (show y ≤ A.through from edge.le_last)
  have loc : Local (s*A.pivot) U.last (s*x) (s*y) ↔ Local A.pivot G.last x y :=
    local_scale ab p _ _
  have ex : old (s*A.pivot) U.last (s*x) = s * old A.pivot G.last x := (scaled_head ab p x).2
  have ey : old (s*A.pivot) U.last (s*y) = s * old A.pivot G.last y := (scaled_head ab p y).2
  by_cases l : Local A.pivot G.last x y
  · refine (copy_local (G := U) (loc.mpr l)).mpr ⟨lt,le,?_⟩
    rw [ex,ey]
    exact d.head ((copy_local l).mp edge).2.2
  obtain ⟨_,_,jr,hit,over⟩ := (copy_cross l).mp edge
  refine (copy_cross (G := U) (mt loc.mp l)).mpr ⟨lt,le,jr,?_,?_⟩
  · rw [ex,len];exact d.head hit
  rw [ey]
  exact over.imp (congrArg (s * ·)) (fun e => d.head e)

theorem Layout.copy_stars (d : Layout k G B) (q : A.Valid G) (l : i ≤ A.through) :
    Star ((A.dilate (k+2)).result (front k G B)) ((k+2)*i) k := by
  intro j lt
  let s := k+2
  let U := front k G B
  have ab := q.pivot.lt
  have m : 1 < s := by unfold s; omega
  have n : j+2 < s := by unfold s; omega
  have X := scaled ab m i
  have Y := scaled ab n i
  have loc : Local (s*A.pivot) U.last (s*i+1) (s*i+(j+2)) :=
    .inr (X.1.trans Y.1.symm)
  have eq : s*i+1+(j+1) = s*i+(j+2) := by omega
  change (U.copy (s*A.pivot) A.row (cap s A.through)).Edge 1 (s*i+1) (s*i+1+(j+1))
  rw [eq]
  refine (copy_local loc).mpr ⟨by omega,cap_near l n,?_⟩
  have len : U.last = s*G.last := rfl
  rw [len,X.2,Y.2]
  have ob := old_lt ab i
  have lim : s*old A.pivot G.last i+(j+2) ≤ U.last := Nat.le_of_lt (scaled_lt ob n)
  apply (d.sub.agree _ _ _ lim).mpr
  rw [show s*old A.pivot G.last i+(j+2) = s*old A.pivot G.last i+1+(j+1) by omega]
  exact d.stars _ (Nat.le_of_lt ob) j lt

theorem Layout.copy (d : Layout k G B) (q : A.Valid G) :
    Layout k (A.result G) ((A.dilate (k+2)).result (front k G B)) :=
  ⟨rfl,fun _ _ _ e => d.copy_heads q e,fun _ l => d.copy_stars q l⟩

end FiniteCopy
