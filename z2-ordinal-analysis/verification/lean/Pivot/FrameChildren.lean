import FrameMirror

namespace Frame
open Sites Piece Panel Places

/-! Converting a tip's places into masks and proving successful
membership for every digit at the selected distinguished vertex. -/

open Classical in
noncomputable def encode (f : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => if f n then encode f n ||| 2^n else encode f n

theorem encode_read (f : Nat → Prop) {j n : Nat} (m : j < n) :
    (encode f n).testBit j = true ↔ f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [encode]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ m) with rfl|t
    · split
      · next u => simp [u]
      next u =>
        have off : ∀ k, k ≤ j → (encode f k).testBit j = false := by
          intro k a
          induction k with
          | zero => simp [encode]
          | succ k ih =>
            rw [encode];split <;> simp [ih (by omega),Nat.testBit_two_pow_of_ne (show k≠j by omega)]
        simp [off j (Nat.le_refl _),u]
    split
    · simpa only [Nat.testBit_or,Nat.testBit_two_pow_of_ne (Nat.ne_of_gt t),Bool.or_false] using ih t
    exact ih t

variable {L : Type} [Sites L] {h : Nat} {R : Levels L}
  {C : Table L (Piece h)} {u v e f : World L} {A B : L} {P : Spine (Piece h)}
  {J : Masks} {s i a n : Nat} {Z : Piece h} {Q : Chunk (Piece h)}

theorem masks_exist (l : 2 ≤ s) (w : Z.n = a+n) :
    ∃ J : Masks, J.matching n a s Z := by
  refine ⟨fun i => encode (fun j => j<s ∧ Z.pin j (a+i) 0) (h+2),?_⟩
  intro i p j b m
  rw [enabled,encode_read _ m]
  by_cases t : j = 1
  · subst j
    exact iff_of_true (.inl rfl) ⟨l,Z.first (by omega)⟩
  simp only [t,false_or,show 2≤j by omega,true_and]

theorem high_masks (b : Band good C u (A::e) P) (l : 2 ≤ s)
    (z : Vertex R (B::reach u (A::e)) Z) (pivot : Z.pin s u.length 0) :
    R s A B ∧ ∃ J : Masks, J.matching P.count u.length s Z ∧
      Short h s J (A::e) ∧ Carries h R J (A::e) B := by
  rw [Vertex] at z
  obtain ⟨_,n,v⟩ := z
  rw [reach_length,b.length] at n
  obtain ⟨J,m⟩ := masks_exist l n
  refine ⟨v (.prev (AtPos.get _ (i:=0) (by simp))) l pivot,J,m,?_,?_⟩
  · intro i p j k u0 ok
    rw [b.length] at p
    exact ((m i p j (by omega) u0).mp ok).1
  intro i M pos j k u0 ok
  have p : i < (A::e).length := by
    have u := (AtPos.get ([] : List L) pos).lt
    simpa using u
  rw [b.length] at p
  have pin := ((m i p j (by omega) u0).mp ok).2
  exact v (.prev (AtPos.get _ pos)) k pin

theorem Certified.stack (c : Certified good C u Q) (l : WorldOK u) (d : System good C)
    (q : Nat) : C u (Q.stack q) := by
  induction q with
  | zero => exact c.close
  | succ q ih => exact c.same d (d.sealed (Piece.bottom _)) l ih

/-- At the start of the copied interval. The folded graph has a
certificate at some endpoint extending the earlier labels. -/
theorem Band.atRoot (b : Band good C u (A::e) P) (d : System good C)
    (m : Mirrors R C) (w : WorldOK (B::reach u (A::e)))
    (z : Vertex R (B::reach u (A::e)) Z)
    (l : 0 < s) (pivot : Z.pin s u.length 0) (last : s=1 → P.count=1) (q : Nat) :
    ∃ Y M k, WorldOK (M::u) ∧ C (M::u) Y ∧ (P.fill Z).Echo Y 0 k s q := by
  have size : Z.body.size = 1 := z.1
  have n : Z.n = u.length+P.count := by rw [←b.length,←reach_length];exact z.2.1
  by_cases low : s=1
  · have one := last low
    subst s
    cases b with
    | last o c => exact ⟨_,_,_,o,c.stack o d q,c.rises.low_image n size q⟩
    | @head _ f _ Q P o c g => rw [Spine.count] at one;have := P.pos;omega
  have hi := (Z.dom pivot).2.1
  have t : 2 ≤ s := by omega
  obtain ⟨v,J,k,g,f⟩ := high_masks b t z pivot
  obtain ⟨M,ok,x⟩ := b.replay d m t hi v w g f q
  exact ⟨_,_,_,ok,x,b.bank.high_image n size l k q⟩

theorem Band.atMark (b : Band good C u (A::e) P) (d : System good C)
    (m : Mirrors R C) (w : WorldOK (B::reach u (A::e)))
    (z : Vertex R (B::reach u (A::e)) Z) (g : i < P.count)
    (l : 0 < s) (pivot : Z.pin s (u.length+i) 0) (last : s=1 → i+1=P.count) (q : Nat) :
    ∃ Y M k, WorldOK (M::u) ∧ C (M::u) Y ∧ (P.fill Z).Echo Y (P.mark i) k s q := by
  generalize eq : A::e = f at b w z
  induction b generalizing i A e with
  | @last u U Q o c =>
    cases eq
    rw [Spine.count] at g
    obtain rfl : i=0 := by omega
    exact (Band.last o c).atRoot d m w z l pivot (fun _ => rfl) q
  | @head u f U Q P o c b ih =>
    cases eq
    cases i with
    | zero =>
      exact (Band.head o c b).atRoot d m w z l pivot (fun t => (last t).symm) q
    | succ i =>
      cases f with
      | nil =>
        have eq := b.length
        rw [List.length_nil] at eq
        have := P.pos;omega
      | cons E e =>
        rw [Spine.count] at g last
        have src : Z.pin s ((U::u).length+i) 0 := by
          rw [show (U::u).length+i=u.length+(i+1) by rw [List.length_cons];omega]
          exact pivot
        have v : s=1 → i+1=P.count := fun a => Nat.succ.inj (last a)
        obtain ⟨Y,M,k,t,x,y⟩ := ih (i:=i) (A:=E) (e:=e) (by omega) src v rfl w z
        exact ⟨_,_,_,o,c.above d t (by simp) x,c.rises.liftEcho y⟩

end Frame
