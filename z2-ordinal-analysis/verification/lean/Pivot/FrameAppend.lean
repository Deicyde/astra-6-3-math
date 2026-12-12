import FrameLift

/-! Appending one more copy. No restriction is imposed on how many
blocks already intervene between the new block and an old source. -/
namespace Frame.Panel
variable {h j x y p d s q : Nat} {A B C : Panel h} {f : Ink}

theorem Echo.loc_end (e : A.Echo B p d s q) (y : Nat) :
    loc p d (q+1) y = B.size+y := by rw [loc,e.dst,Nat.add_assoc]

theorem Echo.loc_prev (e : A.Echo B p d s q) {i : Nat} (a : i ≤ q) (b : y < d) :
    loc p d i y < B.size := by rw [e.dst];exact loc_hi a b _

theorem Echo.append (e : A.Echo B p d s q) (l : C.size = d)
    (data : ∀ j x y, j < h+2 → x < y → y < d →
      (C.E j x y ↔ A.E j (p+x) (p+y)))
    (early : ∀ j x y, j < h+2 → x < p → y < d →
      (f j x y ↔ A.E j x (p+y)))
    (links : ∀ j i x y, j < h+2 → i ≤ q → x < d → y < d →
      (f j (loc p d i x) y ↔
        j < s ∧ A.E j (p+x) (p+d) ∧ (y = 0 ∨ A.E j p (p+y)))) :
    A.Echo (B.join C f) p d s (q+1) := by
  have v := e.dst
  have p0 := e.pos
  refine ⟨p0,e.src,by rw [join_size,l,v,Nat.mul_succ d (q+1)];omega,?_,?_,?_,?_⟩
  · intro j x y b m n
    rw [left _ _ (by omega)]
    exact e.keep _ _ _ b m n
  · intro j x i y b m n t
    rcases Nat.eq_or_lt_of_le n with rfl|a
    · rw [e.loc_end,across _ b (by omega) (by omega)]
      exact early _ _ _ b m t
    have u := Nat.le_of_lt_succ a
    rw [left _ _ (e.loc_prev u t)]
    exact e.past _ _ _ _ b m u t
  · intro j i x y b m n t
    rcases Nat.eq_or_lt_of_le m with rfl|a
    · rw [e.loc_end,e.loc_end,right];exact data _ _ _ b n t
    have u := Nat.le_of_lt_succ a
    rw [left _ _ (e.loc_prev u t)]
    exact e.inside _ _ _ _ b u n t
  intro j i k x y b ik m n t
  rcases Nat.eq_or_lt_of_le m with rfl|a
  · have u := Nat.le_of_lt_succ ik
    rw [e.loc_end,across _ b (e.loc_prev u n) (by omega)]
    exact links _ _ _ _ b u n t
  have u := Nat.le_of_lt_succ a
  rw [left _ _ (e.loc_prev u t)]
  exact e.cross _ _ _ _ _ b ik u n t

/-- The disjoint repetitions also work if only the truncated
graph is known to be terminating. -/
theorem repeats (l : A.size = d+1) (p : 0 < d) (u : A.drop.Win) (q : Nat) :
    ∃ B, A.Echo B 0 d 0 q ∧ B.Win := by
  induction q with
  | zero => exact ⟨_,echo_zero (by omega) p 0,u⟩
  | succ q ih =>
    obtain ⟨B,e,t⟩ := ih
    refine ⟨_,?_,t.sum u⟩
    apply e.append (by rw [drop_size,l];omega)
    · intro j x y _ _ m
      rw [drop_in (by omega),Nat.zero_add,Nat.zero_add]
    · intros;omega
    intro j i x y _ _ _ _
    exact iff_of_false id (fun z => by have := z.1;omega)

end Frame.Panel
