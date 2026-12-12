import FramePins

/-! A ground suffix can receive new color-zero sources from a
context. It receives no new source of higher color. -/
namespace Frame.Piece
open Panel Places
variable {h p d s q a b : Nat} {X Y Z : Piece h} {A B : Panel h}
  {r : Slot} {t : Test (Piece h)}

structure Bare (X : Piece h) : Prop where
  long : 1 < X.body.size
  off : ∀ j i, ¬X.pin j i (X.body.size-1)
  low : ∀ ⦃j⦄, X.body.E j 0 (X.body.size-1) → j = 0

theorem bare_push (X : Piece h) (m : 0 < A.size) : (X.push A).Bare := by
  have pos := X.pos
  refine ⟨by rw [push_size];omega,?_,?_⟩
  · intro j i
    rw [push_pin,push_size]
    intro e;have := X.dom e;omega
  intro j e
  have l := ((X.push A).body.dom e).1
  rw [push_size,push_body,show X.body.size+A.size-1=X.body.size+(A.size-1) by omega,
    Panel.across _ l pos (by omega)] at e
  exact e.2

theorem Bare.left (g : X.Bare) (Y : Piece h) : (Y.pair X).Bare := by
  have v := g.long
  have pos := Y.pos
  have m : (Y.pair X).body.size-1 = Y.body.size+(X.body.size-1) := by rw [pair_size];omega
  refine ⟨by rw [pair_size];omega,?_,?_⟩
  · intro j i
    by_cases hi : i < Y.n
    · rw [m,pair_right _ hi];exact g.off _ _
    exact no_pin (by rw [pair_n];omega)
  intro j e
  have l := ((Y.pair X).body.dom e).1
  rw [m,pair_body,Panel.across _ l pos (by omega),link] at e
  exact e.2.resolve_right (g.off _ _)

theorem Bare.top (g : X.Bare) (t : X.body.Top p s) (Y : Piece h) :
    (Y.pair X).body.Top (Y.body.size+p) s := by
  rw [pair_body]
  apply t.join
  intro j x _ _ b
  have l := b.2.resolve_right (g.off _ _)
  omega

theorem Bare.plant (g : X.Bare) (m : r.pos ≤ X.n) : (Piece.plant r X).Bare := by
  refine ⟨by rw [plant_body];exact g.long,?_,by rw [plant_body];exact g.low⟩
  intro j i e
  have t := (Piece.plant r X).dom e
  rw [plant_body] at e
  rcases Nat.lt_trichotomy i r.pos with b|rfl|b
  · exact g.off _ _ ((plant_before m b).mp e)
  · have k := ((plant_at m t.1 t.2.1 (by have := g.long;omega)).mp e).2
    rw [source] at k
    split at k
    · have := g.long
      rcases k with w|w
      · omega
      have := g.low w;omega
    exact g.off _ _ k
  cases i with
  | zero => omega
  | succ i => exact g.off _ _ ((plant_after m (by omega)).mp e)

theorem Echo.through (c : X.Echo Y p d s q) (b : X.Bare)
    (u : X.body.Top p s) (l : 0 < p) (o : Op a z t) (n : ar X = a) :
    ∃ k, 0 < k ∧ (t.use X).Bare ∧ (t.use X).body.Top k s ∧
      (t.use X).Echo (t.use Y) k d s q := by
  induction o generalizing p X Y with
  | pass => exact ⟨_,l,b,u,c⟩
  | @extra a r e =>
    have m : r.pos ≤ X.n := show r.pos ≤ ar X by omega
    exact ⟨_,l,b.plant m,by change (Piece.plant r X).body.Top _ _;rw [plant_body];exact u,c.plant l m⟩
  | @add a Z _ => exact ⟨_,by omega,b.left Z,b.top u Z,c.left Z⟩
  | chain f _ ih jh =>
    obtain ⟨_,h,i,j,k⟩ := ih c b u l n
    exact jh k i j h (f.arity n)

theorem Bare.opWin (b : X.Bare) (u : X.body.Top p s) (l : 0 < p)
    (o : Op (ar X) a t)
    (f : ∀ q, ∃ Y, X.Echo Y p d s q ∧ (t.use Y).body.Win) :
    (t.use X).body.Win := by
  obtain ⟨Y,c,_⟩ := f 0
  obtain ⟨k,_,_,g,e⟩ := c.through b u l o rfl
  apply g.win e.body.src
  intro q
  obtain ⟨Z,eq,w⟩ := f q
  obtain ⟨i,_,_,a,z⟩ := eq.through b u l o rfl
  have same := (g.unique a).1
  subst i
  exact ⟨_,z.body,w⟩

end Frame.Piece
