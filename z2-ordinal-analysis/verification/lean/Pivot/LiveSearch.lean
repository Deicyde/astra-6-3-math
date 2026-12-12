import LiveRoots

/-! A computable search using just the live-root predicate pulled
back along an embedding. The stopping index bounds the time if
there is a successful time at all. -/
namespace SignedRoots

variable (S : Root → Bool)

abbrev Ordered := WellFounded (LiveBefore (fun x => S x = true))

def Next (y x : Root) : Prop := S x = true ∧ y = x.next

theorem next_acc (x : Root) (h : S x = true)
    (w : Acc (LiveBefore (fun x => S x = true)) x) : Acc (Next S) x := by
  induction w with
  | intro x _ ih =>
    constructor
    rintro y ⟨_,rfl⟩
    by_cases m : S x.next = true
    · exact ih x.next ⟨next_before x,m,h⟩ m
    exact Acc.intro _ (fun _ p => False.elim (m p.1))

theorem next_wf (w : Ordered S) : WellFounded (Next S) := by
  constructor
  intro x
  by_cases h : S x = true
  · exact next_acc S x h (w.apply x)
  exact Acc.intro _ (fun _ p => False.elim (h p.1))

def firstGap (w : Ordered S) (x : Root) : Nat :=
  (next_wf S w).fix (C := fun _ => Nat)
    (fun z f => if h : S z = true then f z.next ⟨h,rfl⟩ else z.index) x

theorem firstGap_eq (w : Ordered S) (x : Root) :
    firstGap S w x = if S x then firstGap S w x.next else x.index := by
  rw [firstGap, WellFounded.fix_eq]
  by_cases h : S x = true
  · rw [dif_pos h,if_pos h];rfl
  rw [dif_neg h,if_neg h]

theorem firstGap_misses (w : Ordered S) (x : Root) :
    S ⟨x.program,firstGap S w x⟩ = false := by
  induction x using (next_wf S w).induction with
  | h x ih =>
    rw [firstGap_eq]
    split
    · next h => exact ih _ ⟨h,rfl⟩
    next h => exact Bool.eq_false_iff.mpr h

def search (w : Ordered S) (E : Test) (e : Nat) : Bool :=
  (List.range (firstGap S w ⟨e,0⟩)).any (E e)

theorem search_correct (w : Ordered S) {E : Test}
    (kept : ∀ x, Visible E x → S x = true) (e : Nat) :
    search S w E e = true ↔ ∃ t, E e t = true := by
  rw [search, List.any_eq_true]
  constructor
  · rintro ⟨t,_,h⟩
    exact ⟨t,h⟩
  rintro ⟨t,h⟩
  refine ⟨t,List.mem_range.mpr (Nat.lt_of_not_ge ?_),h⟩
  intro ge
  have y := kept ⟨e,_⟩ ⟨t,h,ge⟩
  have z := firstGap_misses S w ⟨e,0⟩
  exact Bool.noConfusion (z.symm.trans y)

end SignedRoots

#print axioms SignedRoots.firstGap_eq
#print axioms SignedRoots.search_correct
