import PivotClock

/-! Play a complete, independent game on a terminal interval.
Only positive information is prescribed on that interval. The ambient
graph may contain additional edges, including edges from the prefix. -/
namespace FiniteCopy
open Graph

structure Tail (P G B : Graph) : Prop where
  head : P.Initial B
  length : B.last = P.last+1+G.last
  keep : ∀ ⦃j x y⦄, G.Edge j x y → B.Edge j (P.last+1+x) (P.last+1+y)

variable {P G F B A : Graph} {k a b x y t h H r j i D : Nat} {M : YesMetaZFC.BMS.BMSArray}

theorem offset_old (k a b x : Nat) : old (k+a) (k+b) (k+x) = k+old a b x := by
  simp only [old,Nat.add_lt_add_iff_left,Nat.add_sub_add_left]
  split <;> omega

theorem offset_local (k a b x y : Nat) :
    Local (k+a) (k+b) (k+x) (k+y) ↔ Local a b x y := by
  simp only [Local,block,Nat.add_lt_add_iff_left,Nat.add_sub_add_left]

theorem Tail.copy_edge (u : Tail P G B) (e : (G.copy a r t).Edge j x y) :
    (B.copy (P.last+1+a) r (P.last+1+t)).Edge j (P.last+1+x) (P.last+1+y) := by
  let k := P.last+1
  have len : B.last = k+G.last := u.length
  have lt := Nat.add_lt_add_left e.lt k
  have le := Nat.add_le_add_left (show y ≤ t from e.le_last) k
  have l : Local (k+a) B.last (k+x) (k+y) ↔ Local a G.last x y := by
    rw [len,offset_local]
  by_cases loc : Local a G.last x y
  · refine (copy_local (G := B) (l.mpr loc)).mpr ⟨lt,le,?_⟩
    rw [len,offset_old,offset_old]
    exact u.keep ((copy_local loc).mp e).2.2
  obtain ⟨_,_,jr,hit,over⟩ := (copy_cross loc).mp e
  refine (copy_cross (G := B) (mt l.mp loc)).mpr ⟨lt,le,jr,?_,?_⟩
  · rw [len,offset_old]
    exact u.keep hit
  rw [len,offset_old]
  exact over.imp (congrArg (k+·)) (fun q => u.keep q)

theorem Tail.next (u : Tail P G B) (m : Meter B H x t) (q : G.Native i F) (b : i ≤ x) :
    ∃ A, Tail P F A ∧ Meter A H (x+1) (t-1) := by
  have sz := u.length
  cases q with
  | delete size sub =>
    let A := B.truncate (P.last+1+F.last)
    have right : A.Initial B := truncate_initial _ (by omega)
    have step : B.Native 0 A := .delete (by change P.last+1+F.last+1=B.last;omega) right
    refine ⟨_,⟨step.previous u.head (by omega),rfl,?_⟩,m.native step b⟩
    intro j x y e
    exact (right.agree _ _ _ (Nat.add_le_add_left e.le_last _)).mpr
      (u.keep ((sub.agree _ _ _ e.le_last).mp e))
  | expand top pos size same =>
    rename_i a r
    let k := P.last+1
    have len : B.last = k+G.last := sz
    have ab : k+a < B.last := by rw [len];exact Nat.add_lt_add_left top.edge.lt k
    have st : G.last ≤ F.last := expand_length top.edge.lt pos size
    let op : Action := ⟨k+a,r,i,k+F.last⟩
    have v : op.Valid B := by
      refine ⟨top.pos,?_,pos,?_,?_⟩
      · rw [len]; exact u.keep top.edge
      · rw [len]; exact Nat.add_le_add_left st _
      change k+F.last+1 ≤ B.last + (B.last-(k+a))*i
      rw [len,Nat.add_sub_add_left];omega
    have p : P.Initial (op.result B) := by
      refine ⟨Nat.le_trans u.head.length v.before,?_⟩
      intro j x y l
      have small := Nat.le_trans l u.head.length
      exact (u.head.agree _ _ _ l).trans
        (copy_prefix ab (Nat.le_trans small v.before) (by unfold k at len; omega : y < B.last)).symm
    exact ⟨_,⟨p,rfl,fun j x y e => u.copy_edge ((same.edges _ _ _).mp e)⟩, m.action v b⟩

/-- Characterize the suffix duration using its finite path and its
proper prefixes. No well-foundedness assumption is required here. -/
theorem Tail.spend (u : Tail P G B) (m : Meter B H x (D-x)) (f : G.Forest)
    (rep : Matrix.Exact G M) (endAt : Matrix.play M (linear x t) = [])
    (early : ∀ j, j < t → Matrix.play M (linear x j) ≠ []) :
    Meter P H (x+t) (D-(x+t)) := by
  induction t generalizing B G M x with
  | zero => exact False.elim (rep.shows.ne endAt)
  | succ t ih =>
    rw [linear,Matrix.play_cons] at endAt
    rcases Nat.eq_zero_or_pos G.last with z|p
    · have one : t = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro pos
        exact early 1 (by omega) (rep.choose_spec.1.last f z _)
      subst t
      have cut : B.Native 0 P := .delete (by rw [u.length,z,Nat.add_zero]) u.head
      rw [←Nat.sub_sub]
      exact m.native cut (Nat.zero_le _)
    obtain ⟨F,i,step,l,d⟩ := rep.choose_spec.1.reply f p x
    obtain ⟨A,v,a⟩ := u.next m step l
    rw [Nat.sub_sub] at a
    rw [show x+(t+1)=x+1+t by omega]
    exact ih v a (step.forest f) d endAt
      (fun j l => early (j+1) (Nat.succ_lt_succ l))

theorem Tail.clock (u : Tail P (Graph.seed h) B) (m : Meter B H x (D-x)) :
    Meter P H (FiniteCopy.clock h x) (D-FiniteCopy.clock h x) :=
  u.spend m (clique_forest _ _) (Matrix.Exact.seed h) (duration_empty _ _)
    (fun _ l e => Nat.not_le_of_lt l (duration_min e))

end FiniteCopy
