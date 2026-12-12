import FrameChildren
import FrameTables

namespace Frame
open Panel Piece Places

variable {L : Type} [Sites L] {h : Nat} {R : Levels L}
  {C : Table L (Piece h)} {u v e : World L} {A B : L} {P : Spine (Piece h)}
  {Z X : Piece h} {p s i : Nat}

theorem Bank.incoming (b : Bank 0 P) (n : Z.n = P.count) (m : Z.body.size = 1)
    (l : 0 < s) (w : s < h+2) (t : p < P.close.body.size) :
    (P.fill Z).body.E s p ((P.fill Z).body.size-1) ↔
      ∃ i, i < P.count ∧ p = P.mark i ∧ Z.pin s i 0 := by
  have e := b.seam (Z:=Z) (by rw [n,Nat.zero_add])
  have v := e.cross (j:=s) (x:=p) (y:=0) w t Z.pos
  rw [Nat.add_zero] at v
  rw [e.size,m,Nat.add_sub_cancel,v,Spine.port,Spine.feed]
  simp only [Nat.zero_add,Nat.ne_of_gt l,false_and,false_or]

theorem Bank.select (b : Bank 0 P) (n : Z.n = P.count) (m : Z.body.size = 1) :
    ∃ i s, i < P.count ∧ 0 < s ∧ Z.pin s i 0 ∧ (s=1 → i+1=P.count) ∧
      (P.fill Z).body.Top (P.mark i) s := by
  have pos := P.pos
  have k : P.count-1 < P.count := by omega
  have last := b.mark_lt k
  have hit := (b.incoming n m (by decide : 0 < 1) (by omega) last).mpr
    ⟨_,k,rfl,Z.first (by omega)⟩
  rcases (P.fill Z).body.classify with f|⟨p,s,top⟩
  · exact False.elim (f hit)
  have hi := top.bound
  have l := top.high hit
  have sz := (b.seam (Z:=Z) (by rw [n,Nat.zero_add])).size
  obtain ⟨i,r,rfl,g⟩ := (b.incoming n m (s:=s) (p:=p) l hi.1 (by omega)).mp top.edge
  refine ⟨i,s,r,l,g,?_,top⟩
  intro a
  subst s
  have le := top.near hit
  by_cases v : i < P.count-1
  · have := b.mark_strict v k;omega
  omega

theorem Band.finish (b : Band good C [] (A::e) P) (d : System good C)
    (f : Mirrors R C) (w : WorldOK (B::reach [] (A::e)))
    (z : Vertex R (B::reach [] (A::e)) Z) : good (P.fill Z) := by
  have n : Z.n = P.count := by
    have v := z.2.1
    rw [reach_length,List.length_nil,Nat.zero_add,b.length] at v
    exact v
  obtain ⟨i,s,k,l,pin,last,g⟩ := b.bank.select n z.1
  have u := g.bound
  apply g.win (d:=(P.fill Z).body.size-1-P.mark i) (by omega)
  intro q
  obtain ⟨Y,M,a,ok,r,c⟩ := b.atMark d f w z k l (by simpa using pin) last q
  have v := c.body.src
  rw [show (P.fill Z).body.size-1-P.mark i = a by omega]
  exact ⟨_,c.body,(d.now ok r).base rfl⟩

theorem Mirrors.finishes (f : Mirrors R C) (d : System good C) : Finishes good C (Vertex R) := by
  intro A X a
  rcases a.unfold with x|⟨e,P,B,Z,b,w,z,rfl⟩
  · exact single_win x.1
  exact b.finish d f w z

theorem Mirrors.all (f : Mirrors R C) (d : System good C) (c : Coherent h R)
    (l : WorldOK u) (x : Vertex R u X) : C u X :=
  d.toTips c.tips (f.finishes d) l x

theorem Mirrors.singles (f : Mirrors R C) (d : System good C) (c : Coherent h R)
    (l : WorldOK u) (x : Vertex R u X) : Certified good C u (.one X) :=
  d.single l (f.all d c l x)

end Frame
