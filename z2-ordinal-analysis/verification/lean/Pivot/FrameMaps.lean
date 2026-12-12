import FrameCandidates

/-! Transport a failed test down from the end of a chain to a map into
a family at its penultimate label. The claim about each future world
concerns all its members, including those outside the image. -/
namespace Frame
open Places Sites

variable {L T : Type} [Sites L] [Places T]
  {w v u y z e f : World L} {r s q : Route} {A B : L}
  {W : T → Prop} {C : Table L T} {F H : Family L T}
  {X Y Z : T} {t g : Test T}

theorem Late.widen {a b c : Nat} (l : Late a b r) (m : b ≤ c) : Late a c r := by
  induction r generalizing b c with
  | nil => trivial
  | cons p r ih =>
    rw [Late] at l ⊢
    exact ⟨l.1,Nat.le_trans l.2.1 m,ih l.2.2 (Nat.succ_le_succ m)⟩

theorem Path.arity (h : Path u r w) {k} (m : ar X = depth u + k) :
    ar (run r X) = depth w + k := by
  rw [h.fits.ar_run (by omega),h.dep,m];omega

omit [Sites L] [Places T] in
theorem Family.pull_dep (F : Family L T) (e : World L) (l : w ≠ []) :
    depth w+(F.pull e).gain = depth (e++w)+F.gain := by
  rw [depth_stack e l,Nat.add_assoc];rfl

theorem Upper.map (d : System W C) (l : WorldOK (e++w)) (wn : w ≠ [])
    (a : Admits W C (e++w) F) (b : Upper w e s (B::f))
    (h : Witness C (B::(f++w)) F t)
    (g : Admits W C (f++w) H) (m : H.read (f++w) Y) :
    Maps w (F.pull e) (H.pull f) (Test.slots s ▷ t ▷ .add Y) := by
  have n : f++w ≠ [] := by simp [wn]
  have p : Path (e++w) s (B::(f++w)) := b.path
  have endOk := p.ok l
  have k := (endOk.tail n).len
  constructor
  · rw [Family.pull_dep _ e wn,Family.pull_dep _ f wn]
    have o := b.above.widen (Nat.le_add_right _ F.gain)
    have j := depth_stack e wn
    have i := depth_stack f wn
    have cut := p.dep
    rw [depth_cons] at cut
    apply Ports.chain (Ports.slots o (by omega))
    rw [show depth (e++w)+F.gain+s.length = depth (B::(f++w))+F.gain by
      rw [depth_cons];omega]
    apply Ports.chain (h.ports.loosen (by rw [depth_cons];omega))
    rw [←g.arity m]
    change Ports _ (depth (B::(f++w))+0) _ _
    rw [depth_cons]
    have sy := g.arity m
    exact .add (by omega) (by omega) (by omega)
  intro z r path U good
  have src := path.stack e
  have tgt := path.stack f
  have full := tgt.lift B
  have lift : Path (e++z) (shift s r.length) (B::(f++z)) := b.replay path
  have mid := a.forward src lift good
  have val := h.persist full mid
  have yy := g.move tgt m
  have n2 := (tgt.ok (endOk.tail n)).1
  rw [Test.carry,Test.slots_carry,Test.use,Test.slots_use]
  exact d.apply (full.ok endOk) n2 val (g.after tgt) yy

theorem Path.separateEnd (l : WorldOK w) (n : e ≠ [])
    (p : Path (e++w) r (B::u)) :
    ∃ y f t s, u = f++y ∧ Path w t y ∧ Upper y e s (B::f) ∧
      ∀ X : T, depth (e++w) ≤ ar X → run r X = run s (run t X) := by
  obtain ⟨y,b,t,s,eq,h,a,k⟩ := p.separate (T:=T) l
  cases b with
  | nil =>
    have v := a.len
    have m := List.length_pos_iff.mpr n
    rw [List.length_nil] at v;omega
  | cons A f =>
    rw [List.cons_append] at eq
    cases eq
    exact ⟨_,_,_,_,rfl,h,a,k⟩

theorem Admits.laterFail (d : System W C) (l : WorldOK (B::u)) (ne : u ≠ [])
    (a : Admits W C (B::u) F) (m : ar X = depth (B::u)+F.gain)
    (n : ¬F.read (B::u) X) :
    ∃ v r t H Y, Path (B::u) r (B::v) ∧ Witness C (B::v) F t ∧
      Admits W C v H ∧ H.read v Y ∧ ¬H.read v (Y ⋈ t.use (run r X)) := by
  obtain ⟨w,s,t,p,h,bad⟩ := a.reject m n
  obtain ⟨w,rfl⟩ := p.first
  have wn : w ≠ [] := by
    have i := p.len
    rw [List.length_cons,List.length_cons] at i
    have j := List.length_pos_iff.mpr ne
    exact List.length_pos_iff.mp (by omega)
  have sy := p.arity m
  have aty : ar (t.use (run s X)) = depth (B::w) := h.ports.arity sy
  obtain ⟨v,r,H,Y,z,_,g,b,fail⟩ := d.failure (p.ok l) wn aty bad
  rw [h.ports.transport z.fits sy,←run_sum] at fail
  exact ⟨_,_,_,_,_,p.combine z,h.localize z,g,b,fail⟩

end Frame
