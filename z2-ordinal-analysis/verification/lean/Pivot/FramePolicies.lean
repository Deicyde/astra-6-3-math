import FrameObserve

/-! Discharge the finite-pattern transfer property for the recursively
defined observations on any well-founded transitive relation. -/
namespace Frame
open Sites Piece

variable {L : Type} [I : Sites L] {h : Nat}
  {O : Observations L h} {A B M : L} {u e : World L} {P : Spine (Piece h)}

theorem policy_ok (O : Observations L h) (u : World L) :
    @WorldOK L (policy O) u = WorldOK u :=
  switch_ok (I:=policy O) (J:=I) rfl u

theorem policy_above (O : Observations L h) (A : L) (u : World L) :
    @Above L (policy O) A u = Above A u :=
  switch_above (I:=policy O) (J:=I) rfl A u

abbrev Labeled (O : Observations L h) :=
  @Band L (Piece h) (policy O) _ good (chart O)

theorem recorded_band (b : Recorded (records L h) u e P) :
    Labeled (records L h) u e P := by
  induction b with
  | last o c =>
    rw [records_eq] at c
    exact @Band.last _ _ (policy (records L h)) _ _ _ _ _ _ (by rw [policy_ok];exact o) c.2
  | head o c _ ih =>
    rw [records_eq] at c
    exact @Band.head _ _ (policy (records L h)) _ _ _ _ _ _ _ _ (by rw [policy_ok];exact o) c.2 ih

theorem band_recorded (b : Labeled (records L h) u e P) :
    Recorded (records L h) u e P := by
  unfold Labeled at b
  induction b with
  | last o c =>
    rw [policy_ok] at o
    exact Recorded.last o (by rw [records_eq];exact ⟨o,c⟩)
  | head o c _ ih =>
    rw [policy_ok] at o
    exact Recorded.head o (by rw [records_eq];exact ⟨o,c⟩) ih

theorem policy_coherent (O : Observations L h) :
    @Coherent L h (rows O) (policy O) := by
  refine @Coherent.mk _ _ _ (policy O) ?_ ?_
  · exact fun {_ _ _ _} a b => rows_trans a b
  intro A B n j a m l u
  exact a j m l u

theorem policy_mirrors (h : Nat) : @Mirrors L (policy (records L h)) h
    (rows (records L h)) (chart (records L h)) := by
  intro s A B u e P J _ _ rel b o k v
  have x := band_recorded b
  have gu : Above A u := by
    cases x with
    | last l | head l => exact (show Above A u ∧ Orderly u from l.2).1
  rw [policy_ok] at o
  have gb := (show Above B (reach u (A::e)) ∧ _ from o.2).1
  have y : Uses h s (rows (records L h)) J (A::e) B :=
    fun i M g j p m _ r => v i M g j p m r
  obtain ⟨f,a,l,r⟩ := (rows_iff.mp rel).2 u P J gu ⟨_,x,gb,y⟩
  refine ⟨_,recorded_band a,by rw [policy_above];exact l,?_⟩
  intro i M z j b0 b1 en
  have m := (AtPos.get ([] : World L) z).lt
  rw [reach_length,List.length_nil,Nat.zero_add,Nat.zero_add,a.length,←x.length] at m
  exact r i M z j b0 b1 (k i m j b0 b1 en) en

end Frame
