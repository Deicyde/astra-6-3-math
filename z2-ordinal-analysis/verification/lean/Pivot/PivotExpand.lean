import PivotParents

/-! The literal block list of a BM4 expansion at a nonterminal column. -/
namespace FiniteCopy.Matrix
open Graph YesMetaZFC.BMS

variable {G : Graph} {M : BMSArray} {h j r y x a i n : Nat}

theorem Display.pivot (d : Display G h M) (f : G.Forest) (top : G.Top a (r+1)) :
    maximalParentRow M = some r ∧ YesMetaZFC.BMS.parent r M G.last = some a := by
  have l : r < h := d.colors top.edge
  have eq := (d.parent f l (Nat.le_refl _)).exact top.edge (fun _ e => top.nearest e)
  refine ⟨?_,eq⟩
  obtain ⟨c,q,p⟩ := d.read G.last (Nat.le_refl _)
  rw [maximalParentRow,d.width]
  simp only [q,Option.map_some,Option.getD_some,p.1]
  apply (greatest _ _).exact ⟨l,by rw [eq];rfl⟩
  intro k hk
  obtain ⟨b,e⟩ := (d.parent f hk.1 (Nat.le_refl _)).isSome.mp hk.2
  exact Nat.le_of_succ_le_succ (top.highest e)

theorem Display.ascends (d : Display G h M) (f : G.Forest) (jh : j < h)
    (ay : a ≤ y) (ly : y ≤ G.last) (r : Nat) :
    ascending M r a (y-a) j = true ↔ j+1 < r+1 ∧ G.Over (j+1) a y := by
  rw [ascending,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,
    Nat.add_sub_of_le ay,d.ancestor f jh ly,Over,Nat.succ_lt_succ_iff]
  have e : y-a = 0 ↔ y = a := by omega
  rw [e]

def packet (G : Graph) (M : BMSArray) (r a k : Nat) :=
  copyBlock M (slice M a (G.last-a)) r a k (M[G.last]?.getD [])

def splice (G : Graph) (M : BMSArray) (r a n : Nat) :=
  M.take a ++ (List.range n).flatMap (packet G M r a)

theorem Display.raw (d : Display G h M) (f : G.Forest) (top : G.Top a (r+1)) (i : Nat) :
    expandRaw M i = splice G M r a (i+1) := by
  obtain ⟨mx,pa⟩ := d.pivot f top
  rw [expandRaw,d.width]
  simp only [mx,pa]
  rfl

theorem Display.short (d : Display G h M) (a : Nat) :
    (slice M a (G.last-a)).length = G.last-a := by
  rw [slice,List.length_take,List.length_drop,d.width,Nat.min_eq_left (by omega)]

theorem Display.slice_read (_d : Display G h M) (ay : a ≤ y) (yb : y < G.last) :
    (slice M a (G.last-a))[y-a]? = M[y]? := by
  rw [slice,List.getElem?_take,if_pos (by omega),List.getElem?_drop,Nat.add_sub_of_le ay]

theorem Display.packet_length (d : Display G h M) (r a k : Nat) :
    (packet G M r a k).length = G.last-a := by
  simp only [packet, copyBlock, List.length_mapIdx,d.short]

theorem splice_succ (G : Graph) (M : BMSArray) (r a n : Nat) :
    splice G M r a (n+1) = splice G M r a n ++ packet G M r a n := by
  simp only [splice,List.range_succ,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.append_assoc]

theorem Display.splice_length (d : Display G h M) (l : a ≤ G.last) (r n : Nat) :
    (splice G M r a n).length = a+(G.last-a)*n := by
  induction n with
  | zero =>
    simp only [splice,List.range_zero,List.flatMap_nil,List.append_nil,
      List.length_take,d.width,Nat.min_eq_left (by omega : a ≤ G.last+1),
      Nat.mul_zero,Nat.add_zero]
  | succ n ih =>
    rw [splice_succ,List.length_append,ih,d.packet_length,Nat.mul_succ,Nat.add_assoc]

theorem Display.splice_early (d : Display G h M) (xa : x < a) (ab : a < G.last)
    (r n : Nat) : (splice G M r a n)[x]? = M[x]? := by
  have l : x < (M.take a).length := by rw [List.length_take,d.width]; omega
  rw [splice,List.getElem?_append_left l,List.getElem?_take,if_pos xa]

theorem Display.splice_read (d : Display G h M) (ay : a ≤ y) (yb : y < G.last)
    (l : i < n) (r : Nat) :
    (splice G M r a n)[place a G.last i y]? = (packet G M r a i)[y-a]? := by
  have ab := Nat.le_trans ay (Nat.le_of_lt yb)
  induction n with
  | zero => omega
  | succ n ih =>
    rw [splice_succ]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|lt
    · have len := d.splice_length ab r i
      rw [List.getElem?_append_right (by rw [len];unfold place;omega),len,
        show place a G.last i y - (a+(G.last-a)*i) = y-a by unfold place; omega]
    rw [List.getElem?_append_left (by
        rw [d.splice_length ab]
        exact place_earlier ay yb (Nat.le_refl _) i lt),ih lt]

end FiniteCopy.Matrix
