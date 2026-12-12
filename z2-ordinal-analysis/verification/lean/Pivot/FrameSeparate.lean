import FrameWorlds

/-! Moving the part of a path at and before a distinguished label
to the beginning. Its remaining operations can be replayed over any
further extension of the lower chain. -/
namespace Frame
open Places Sites

variable {L T : Type} [Sites L] [Places T]
  {w v u y z e g f : World L} {r s t : Route} {p : Slot} {A B : L}

theorem Path.above (h : Path u r v) (x : L) : Above x v = Above x u := by
  induction h with
  | start => rfl
  | next _ b ih => rw [b.above,ih]

omit [Sites L] in
theorem depth_stack (e : World L) (l : w ≠ []) : depth (e++w) = depth w + e.length := by
  have b := List.length_pos_iff.mpr l
  rw [depth,List.length_append,depth]
  omega

theorem Step.divide (l : WorldOK w) (a : Step (e++w) p v) :
    (∃ y, v = e++y ∧ Step w p y) ∨
      ∃ f, v = f++w ∧ depth w < p.pos ∧
      ∀ ⦃t z⦄, Path w t z → Step (e++z) (p.raise t.length) (f++z) := by
  induction e generalizing v with
  | nil => exact .inl ⟨_,rfl,a⟩
  | cons x e ih =>
    rw [List.cons_append] at a
    cases a with
    | @here _ y _ j m next permit =>
      refine .inr ⟨x::y::e,rfl,?_,?_⟩
      · change depth w < (e++w).length
        rw [List.length_append,l.len];omega
      intro t z path
      have eql : (Slot.mk (e++w).length j).raise t.length = ⟨(e++z).length,j⟩ := by
        rw [Slot.raise,List.length_append,List.length_append,path.len,Nat.add_assoc]
      rw [eql]
      exact .here m (by change Above y (e++z);rw [(path.stack e).above];exact next) permit
    | lift step =>
      rcases ih step with ⟨y,rfl,q⟩|⟨f,rfl,b,d⟩
      · exact .inl ⟨y,rfl,q⟩
      exact .inr ⟨x::f,rfl,b,fun {_ _} q => .lift (d q)⟩

structure Upper (w e : World L) (s : Route) (f : World L) : Prop where
  above : Late (depth w) (depth (e++w)) s
  replay : ∀ ⦃t z⦄, Path w t z → Path (e++z) (shift s t.length) (f++z)

theorem Upper.path (a : Upper w e s f) : Path (e++w) s (f++w) := by
  have q := a.replay (Path.start w)
  rw [List.length_nil,shift_zero] at q
  exact q

theorem Upper.len (a : Upper w e s f) : f.length = e.length+s.length := by
  have l := a.path.len
  rw [List.length_append,List.length_append] at l
  omega

theorem Upper.add (a : Upper w e s f) (l : depth w < p.pos)
    (q : ∀ ⦃t z⦄, Path w t z → Step (f++z) (p.raise t.length) (g++z)) :
    Upper w e (s++[p]) g := by
  have b := q (Path.start w)
  rw [List.length_nil,Slot.raise_zero] at b
  refine ⟨a.above.sum ?_,?_⟩
  · rw [←a.path.dep]
    exact ⟨l,b.bound,trivial⟩
  intro t z h
  rw [shift_sum]
  exact .next (a.replay h) (q h)

theorem Upper.after (a : Upper w e s f) (q : Path w t v) :
    Upper v e (shift s t.length) f := by
  constructor
  · rw [q.dep,(q.stack e).dep]
    exact a.above.raised _
  intro r z h
  rw [shift_twice,←List.length_append]
  exact a.replay (q.combine h)

/-- The factorization contains an equality of operations on arbitrary
terms of sufficient arity, not an assertion about a single input. -/
theorem Path.separate (l : WorldOK w) (h : Path (e++w) r v) :
    ∃ y f t s, v = f++y ∧ Path w t y ∧ Upper y e s f ∧
      ∀ X : T, depth (e++w) ≤ ar X → run r X = run s (run t X) := by
  induction h with
  | start =>
    refine ⟨w,e,[],[],rfl,.start _,⟨trivial,?_⟩,fun X _ => rfl⟩
    exact fun {_ _} _ => .start _
  | @next u v r p a b ih =>
    obtain ⟨y,f,t,s,rfl,base,up,eq⟩ := ih
    rcases b.divide (base.ok l) with ⟨z,rfl,step⟩|⟨g,rfl,hi,lift⟩
    · have st := Path.single step
      refine ⟨z,f,t++[p],shift s 1,rfl,base.next step,up.after st,?_⟩
      intro X m
      rw [run_sum,eq X m,run_sum]
      apply up.above.commute step.bound
      rw [(base.stack e).dep,base.fits.ar_run (by rw [depth_stack e l.1] at m;omega)]
      omega
    refine ⟨y,g,t,s++[p],rfl,base,up.add hi lift,?_⟩
    intro X m
    rw [run_sum,eq X m,run_sum]

end Frame
