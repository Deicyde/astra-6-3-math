import PivotExpand

/-! A whole BM4 digit, including deletion and normalization, preserves
the display relation. -/
namespace FiniteCopy.Matrix
open Graph YesMetaZFC.BMS

variable {G F : Graph} {M : BMSArray} {h j r y x a i n t : Nat}

theorem Display.packet_read (d : Display G h M) (f : G.Forest)
    (pivot : G.Edge (r+1) a G.last) (ay : a ≤ y) (yb : y < G.last)
    (bound : place a G.last i y ≤ t) :
    ∃ c, (packet G M r a i)[y-a]? = some c ∧
      Column (G.copy a (r+1) t) h (place a G.last i y) c := by
  obtain ⟨c,read,val⟩ := d.read _ (Nat.le_of_lt yb)
  obtain ⟨ca,first,va⟩ := d.read _ (Nat.le_of_lt pivot.lt)
  obtain ⟨cb,last,vb⟩ := d.read _ (Nat.le_refl _)
  have head := d.slice_read (Nat.le_refl _) pivot.lt
  rw [Nat.sub_self] at head
  simp only [packet,copyBlock,List.head?_eq_getElem?,head,first,last,Option.getD_some,
    List.getElem?_mapIdx,d.slice_read ay yb,read,Option.map_some]
  refine ⟨_,rfl,by rw [List.length_mapIdx,val.1],?_⟩
  intro j jh
  rw [List.getElem?_mapIdx,val.2 j jh,f.copy_coordinate pivot ay yb bound,
    increment]
  simp only [Option.map_some,va.2 j jh,vb.2 j jh]
  simp only [d.ascends f jh ay (Nat.le_of_lt yb)]
  split <;> simp [*]

theorem Display.spliced (d : Display G h M) (f : G.Forest)
    (pivot : G.Edge (r+1) a G.last)
    (sz : t+1 = G.last+(G.last-a)*n) :
    Display (G.copy a (r+1) t) h (splice G M r a (n+1)) := by
  have ab := pivot.lt
  have len : t+1 = a+(G.last-a)*(n+1) := by rw [Nat.mul_succ]; omega
  refine ⟨d.colors.copy _ _ _,(d.splice_length (Nat.le_of_lt ab) r _).trans len.symm,?_⟩
  intro x xt
  change x ≤ t at xt
  by_cases xa : x < a
  · obtain ⟨c,e,p⟩ := d.read x (by omega)
    refine ⟨c,(d.splice_early xa ab _ _).trans e,p.1,?_⟩
    intro j jh
    rw [copy_early_depth ab xa xt]
    exact p.2 j jh
  have ax := Nat.le_of_not_gt xa
  have ay := old_ge ax G.last
  have yb := old_lt ab x
  have atX := place_old ab x
  have ib : block a G.last x < n+1 := by
    apply Nat.lt_of_not_ge
    intro big
    have m := Nat.mul_le_mul_left (G.last-a) big
    unfold place at atX
    omega
  have bound : place a G.last (block a G.last x) (old a G.last x) ≤ t := by rwa [atX]
  obtain ⟨c,e,p⟩ := d.packet_read f pivot ay yb bound
  have q := d.splice_read ay yb ib r
  rw [atX] at q p
  exact ⟨c,q.trans e,p⟩

theorem Display.positive (d : Display G h M) (f : G.Forest) (top : G.Top a r)
    (sz : t+1 = G.last+(G.last-a)*n) :
    Display (G.copy a r t) h (expandRaw M n) := by
  cases r with
  | zero => exact False.elim (Nat.lt_irrefl _ top.pos)
  | succ r =>
    rw [d.raw f top]
    exact d.spliced f top.edge sz

/-- At digit zero the array can have a parent, or no parent at all. -/
theorem Display.delete (d : Display G h M) (f : G.Forest) (sz : F.last+1 = G.last)
    (sub : F.Initial G) : Display F h (expandRaw M 0) := by
  by_cases has : ∃ x, G.Edge 1 x G.last
  · obtain ⟨x,e⟩ := has
    have top := selected_top d.colors (by decide : 0 < 1) e
    have len : F.last+1 = G.last+(G.last-G.parent (G.highest h))*0 := by
      simp [sz]
    apply (d.positive f top len).change
    exact (Initial.mk (Nat.le_refl _) (fun j x y l => (sub.agree _ _ _ l).trans
      (copy_prefix top.edge.lt l (by omega : y < G.last)).symm)
      : F.Initial (G.copy (G.parent (G.highest h)) (G.highest h) F.last)).same rfl
  have no : maximalParentRow M = none := by
    obtain ⟨c,e,p⟩ := d.read _ (Nat.le_refl _)
    rw [maximalParentRow,d.width]
    simp only [e,Option.map_some,Option.getD_some,p.1]
    have s := greatest h (fun j => (YesMetaZFC.BMS.parent j M G.last).isSome)
    cases q : greatestBelow? h (fun j => (YesMetaZFC.BMS.parent j M G.last).isSome) with
    | none => rfl
    | some j =>
      obtain ⟨l,v⟩ := s.sound j q
      obtain ⟨x,hit⟩ := (d.parent f l (Nat.le_refl _)).isSome.mp v
      exact (has ⟨x,f.down (Nat.succ_le_succ (Nat.zero_le _)) hit⟩).elim
  have init := d.initial sub
  rw [sz] at init
  rw [expandRaw,d.width]
  simp only [no]
  exact init

theorem Display.native (d : Display G h M) (f : G.Forest) (step : G.Native n F) :
    Shows F (expand M n) := by
  have raw : Display F h (expandRaw M n) := by
    cases step with
    | expand top _ sz eq => exact (d.positive f top sz).change eq
    | delete sz sub => exact d.delete f sz sub
  exact ⟨_,raw.trim⟩

end FiniteCopy.Matrix
