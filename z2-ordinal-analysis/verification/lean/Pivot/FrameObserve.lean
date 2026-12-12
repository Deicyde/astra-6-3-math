import FrameRequest

/-! Mutual bookkeeping is stratified. Comparisons into B refer only
to the observations strictly below B, and the same is therefore true
of the computation of the observations at B. -/
namespace Frame
open Sites Piece

variable {L : Type} [I : Sites L] {h : Nat}
  {O V : Observations L h} {A B M : L} {s : Nat}

def EarlierData (O V : Observations L h) (B : L) :=
  ∀ M, rel M B → O M = V M

theorem EarlierData.symm (d : EarlierData O V B) : EarlierData V O B :=
  fun M g => (d M g).symm

theorem EarlierData.less (d : EarlierData O V B) (a : rel A B) : EarlierData O V A :=
  fun M g => d M (I.trans g a)

theorem rows_equal (d : EarlierData O V B) (s : Nat) (A : L) :
    rows O s A B ↔ rows V s A B := by
  induction s using Nat.strongRecOn generalizing A B with
  | ind s ih =>
    rw [rows_iff,rows_iff]
    constructor
    · rintro ⟨a,k⟩
      refine ⟨a,?_⟩
      intro u P J l x
      have y := x.change d.symm (S:=rows O) (fun j t M _ => (ih j t d M).symm)
      exact (k _ _ _ l y).change (d.less a) (fun j t M _ => ih j t (d.less a) M)
    rintro ⟨a,k⟩
    refine ⟨a,?_⟩
    intro u P J l x
    have y := x.change d (S:=rows V) (fun j t M _ => ih j t d M)
    exact (k _ _ _ l y).change (d.less a).symm
      (fun j t M _ => (ih j t (d.less a) M).symm)

@[instance_reducible] def policy (O : Observations L h) : Sites L where
  rel := I.rel
  wf := I.wf
  trans := I.trans
  permit A B n := ∀ j, 2 ≤ j → j < h+2 → enabled n j → rows O j A B

theorem policy_local (d : EarlierData O V B) : Local (policy O) (policy V) B := by
  refine ⟨rfl,?_⟩
  intro M N j n _
  have r : EarlierData O V N := by
    rcases n with rfl|a
    · exact d
    exact d.less a
  exact ⟨fun m k l w u => (rows_equal r k M).mp (m k l w u),
    fun m k l w u => (rows_equal r k M).mpr (m k l w u)⟩

noncomputable def chart (O : Observations L h) : Table L (Piece h) :=
  @values L (Piece h) (policy O) _ good

theorem chart_eqn (O : Observations L h) :
    @System L (Piece h) (policy O) _ good (chart O) :=
  @values_system L (Piece h) (policy O) _ _

def observe (O : Observations L h) : Observations L h :=
  fun A u Q => WorldOK (A::u) ∧
    @Certified L (Piece h) (policy O) _ good (chart O) (A::u) Q

theorem observe_congr (d : EarlierData O V B) : observe O B = observe V B := by
  funext u Q
  apply propext
  unfold observe
  apply and_congr_right
  intro l
  have l' : @WorldOK L (policy O) (B::u) := by rw [←switch_ok (I:=I) (J:=policy O) rfl];exact l
  exact (policy_local d).certificate (chart_eqn O) (chart_eqn V) l' Q

open Classical in
noncomputable def earlier (B : L)
    (f : ∀ A, rel A B → World L → Chunk (Piece h) → Prop) : Observations L h :=
  fun A => if t : rel A B then f A t else fun _ _ => False

noncomputable def records (L : Type) [U : Sites L] (h : Nat) : Observations L h :=
  U.wf.fix (C:=fun _ => World L → Chunk (Piece h) → Prop)
    (fun B f => observe (earlier B f) B)

theorem records_eq (h : Nat) (B : L) :
    records L h B = observe (records L h) B := by
  conv => lhs;unfold records;rw [WellFounded.fix_eq]
  apply observe_congr
  intro M m
  rw [earlier,dif_pos m]
  rfl

end Frame
