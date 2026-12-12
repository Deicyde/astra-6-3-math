import PivotWidthPay

/-! The first physical row of a clique with k+1 extra leaves
can produce x+1 copies of the corresponding k-leaf block. -/
namespace FiniteCopy.Width
open Graph

variable {G : Graph} {h b k x p j u v i n : Nat}

def fanStep (p b k x : Nat) : Action :=
  ⟨p,1,x,p+(b+k+1)*x+(b+k)⟩

theorem Block.request (a : Block G h b (k+1) p) (len : G.last = p+(b+(k+1)))
    (pos : 0 < x) : (fanStep p b k x).Valid G := by
  have e := a.leaves k (Nat.lt_succ_self _)
  rw [show p+b+(k+1) = G.last by omega] at e
  have le : 0 < (b+k+1)*x := Nat.mul_pos (Nat.zero_lt_succ (b+k)) pos
  refine ⟨Nat.zero_lt_succ _,e,pos,?_,?_⟩
  · change G.last ≤ p+(b+k+1)*x+(b+k)
    omega
  change p+(b+k+1)*x+(b+k)+1 ≤ G.last + (G.last-p)*x
  rw [show G.last-p=b+k+1 by omega]
  omega

theorem fan_edge (len : G.last = p+(b+(k+1))) (l : i ≤ x)
    (e : G.Edge j u v) (lo : p ≤ u) (hi : v < G.last) :
    ((fanStep p b k x).result G).Edge j (u+(b+k+1)*i) (v+(b+k+1)*i) := by
  have d : G.last-p = b+k+1 := by omega
  have lim : place p G.last i v ≤ p+(b+k+1)*x+(b+k) := by
    rw [place,d]
    have a := Nat.mul_le_mul_left (b+k+1) l
    omega
  have step := (copy_within (r := 1) lo e.lt hi lim).mpr e
  simp only [place,d] at step
  exact step

theorem Block.copies (a : Block G h b (k+1) p) (len : G.last = p+(b+(k+1)))
    (x : Nat) : Stack ((fanStep p b k x).result G) h b k p x := by
  refine ⟨rfl,?_⟩
  intro i l
  constructor
  · intro j u v e
    have bound := (clique_edge.mp e).2.1
    have step := fan_edge len l (a.keep e) (by omega) (by omega)
    rw [show p+u+(b+k+1)*i = p+(b+k+1)*i+u by omega,
        show p+v+(b+k+1)*i = p+(b+k+1)*i+v by omega] at step
    exact step
  intro z lt
  have step := fan_edge len l (a.leaves z (by omega)) (Nat.le_refl _) (by omega)
  rw [show p+b+(z+1)+(b+k+1)*i = p+(b+k+1)*i+b+(z+1) by omega] at step
  exact step

theorem pay (h b k : Nat) : Pay h b k := by
  induction k with
  | zero => exact pay_zero h b
  | succ k ih =>
    intro G p x D m pos len a
    have v := a.request len pos
    have step := m.action v (Nat.le_refl _)
    rw [Nat.sub_sub] at step
    have stack := ih.many step (Nat.zero_lt_succ _) (a.copies len x)
    refine stack.transfer ?_
    intro q e
    have before : G.last ≤ p+(b+k+1)*x+(b+k) := v.before
    have old := truncate_initial G (by omega : q ≤ G.last)
    have later := truncate_initial ((fanStep p b k x).result G)
      (show q ≤ p+(b+k+1)*x+(b+k) by omega)
    refine Initial.same ?_ rfl
    refine ⟨Nat.le_refl _,?_⟩
    intro j u w l
    change w ≤ q at l
    exact ((old.agree _ _ _ l).trans
      (copy_prefix (by omega : p < G.last) (by omega : w ≤ p+(b+k+1)*x+(b+k))
        (by omega) (r := 1)).symm).trans (later.agree j u w l).symm

end FiniteCopy.Width
