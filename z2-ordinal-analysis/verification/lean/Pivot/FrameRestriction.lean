import FrameMaps

/-! Restriction to any nonempty earlier segment, by induction on the
endpoint. This is the critical strengthening needed in color one. -/
namespace Frame
open Places Sites
variable {L T : Type} [Sites L] [Places T]
  {w v u y z e f : World L} {r s q : Route} {A B : L}
  {W : T → Prop} {C : Table L T} {F H : Family L T}
  {X Y Z : T} {t g : Test T}

def Pulls (W : T → Prop) (C : Table L T) (B : L) :=
  ∀ ⦃e w F⦄, WorldOK (B::(e++w)) → w ≠ [] →
    Admits W C (B::(e++w)) F → Admits W C w (F.pull (B::e))

theorem Admits.pullFailure (d : System W C)
    (ih : ∀ A, rel A B → Pulls W C A)
    (l : WorldOK (B::(e++w))) (wn : w ≠ [])
    (a : Admits W C (B::(e++w)) F)
    (m : ar X = depth w+(F.pull (B::e)).gain) (n : ¬(F.pull (B::e)).read w X) :
    ∃ v s t, Path w s v ∧ Witness C v (F.pull (B::e)) t ∧ ¬C v (t.use (run s X)) := by
  have ne : e++w ≠ [] := by simp [wn]
  have base := (l.tail ne).cut wn
  have mx := m
  rw [Family.pull_dep _ _ wn,List.cons_append] at mx
  obtain ⟨v,r,t,H,Y,p,h,g,b,bad⟩ := a.laterFail d l ne mx n
  have p' : Path ((B::e)++w) r (B::v) := p
  obtain ⟨z,f,i,s,rfl,first,last,eq⟩ := p'.separateEnd (T:=T) base (by simp)
  have zn := (first.ok base).1
  have low : Admits W C z (H.pull f) := by
    cases f with
    | nil => rw [Family.pull_nil];exact g
    | cons A f =>
      have good : WorldOK (B::A::(f++z)) := p.ok l
      exact ih A good.before (good.tail (by simp)) zn g
  have lift := first.stack (B::e)
  have map := last.map d (lift.ok l) zn (a.after lift) h g b
  have fail : ¬(H.pull f).read z ((Test.slots s ▷ t ▷ .add Y).use (run i X)) := by
    rw [Test.use,Test.slots_use,←eq X (by rw [List.cons_append];omega)]
    exact bad
  obtain ⟨u,q,test,path,ok,no⟩ := map.reject low (first.arity m) fail
  exact ⟨_,_,_,first.combine path,ok,by rw [run_sum];exact no⟩

theorem System.pulls (d : System W C) (c : Sealed W C) (B : L) : Pulls W C B := by
  induction B using (Sites.wf (L:=L)).induction with
  | h B ih =>
    intro e w F l wn a
    have ne : e++w ≠ [] := by simp [wn]
    have low := (l.tail ne).cut wn
    refine ⟨?_,?_,?_,.inr ⟨?_,?_⟩⟩
    · intro v r p Y y
      rw [Family.pull_dep _ _ (p.ok low).1]
      exact a.shape (p.stack (B::e)) y
    · intro v r p z s h Y y
      exact a.forward (p.stack (B::e)) (h.stack (B::e)) y
    · intro v r p X m no
      have k := p.stack e |>.lift B
      exact (a.after k).pullFailure d ih (k.ok l) (p.ok low).1 m no
    · change 0 < (B::e).length+F.gain
      rw [List.length_cons];omega
    intro v r p
    have k := p.stack (B::e)
    exact (a.after k).stable c (k.ok l)

theorem Admits.restrict (a : Admits W C (e++w) F) (d : System W C) (c : Sealed W C)
    (l : WorldOK (e++w)) (wn : w ≠ []) : Admits W C w (F.pull e) := by
  cases e with
  | nil => rw [Family.pull_nil];exact a
  | cons B e => exact d.pulls c B l wn a

/-- A member acts also at its own level. This permits a second
closed copy to be attached without increasing the number of labels. -/
theorem System.same (d : System W C) (c : Sealed W C) (l : WorldOK w) (x : C w X) :
    Acts W C w X := by
  intro F a Y z
  cases w with
  | nil => exact False.elim (l.1 rfl)
  | cons B w =>
    by_cases n : w = []
    · subst w
      exact a.stable c l z (d.shape l x) ((d.now l x).base rfl)
    have low := d.pulls c B (e:=[]) l n a
    exact d.apply l n x low z

end Frame
