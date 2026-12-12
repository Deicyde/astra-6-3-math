import FrameLift
import FramePlaces
import FrameGround

/-! Keeping all the external links in a copy. Extra insertions
commute when the copied interval starts after the first vertex.
Prepending works even for a copy starting at the first vertex. -/
namespace Frame
open Places Panel

namespace Piece
variable {h j i k x y p d s q a b : Nat} {X Y Z : Piece h} {A B : Panel h}
  {r : Slot} {t : Test (Piece h)}

structure Echo (X Y : Piece h) (p d s q : Nat) : Prop where
  body : X.body.Echo Y.body p d s q
  n : Y.n = X.n
  keep : ∀ j i y, y < p → (Y.pin j i y ↔ X.pin j i y)
  past : ∀ j i k y, k ≤ q → y < d →
    (Y.pin j i (loc p d k y) ↔ X.pin j i (p+y))

theorem Echo.left (c : X.Echo Y p d s q) (Z : Piece h) :
    (Z.pair X).Echo (Z.pair Y) (Z.body.size+p) d s q := by
  refine ⟨?_,rfl,?_,?_⟩
  · rw [pair_body,pair_body]
    apply c.body.join
    · intro j x y _ _ m;rw [link,link,c.keep _ _ _ m]
    intro j x i y _ _ a b;rw [link,link,c.past _ _ _ _ a b]
  · intro j i y m
    rcases Panel.split y Z.body.size with v|⟨y,rfl⟩
    · rw [pair_left _ v,pair_left _ v]
    by_cases u : i < Z.n
    · rw [pair_right _ u,pair_right _ u,c.keep _ _ _ (by omega)]
    exact iff_of_false (no_pin (by rw [pair_n];omega)) (no_pin (by rw [pair_n];omega))
  intro j i k y a b
  rw [loc_add,Nat.add_assoc Z.body.size p y]
  by_cases u : i < Z.n
  · rw [pair_right _ u,pair_right _ u,c.past _ _ _ _ a b]
  exact iff_of_false (no_pin (by rw [pair_n];omega)) (no_pin (by rw [pair_n];omega))

theorem push_echo (X : Piece h) (e : A.Echo B p d s q) :
    (X.push A).Echo (X.push B) (X.body.size+p) d s q := by
  refine ⟨?_,rfl,?_,?_⟩
  · rw [push_body,push_body]
    exact e.join _ (by intros;rfl) (by intros;rfl)
  · intro j i y m;rw [push_pin,push_pin]
  intro j i k y _ _
  rw [push_pin,push_pin]
  have := loc_lo (X.body.size+p) d k y
  exact iff_of_false (fun a => by have := (X.dom a).2.2.2;omega)
    (fun a => by have := (X.dom a).2.2.2;omega)

theorem plant_links {z : Nat} (n : Y.n = X.n) (a : r.pos ≤ X.n)
    (v : y < X.body.size) (w : z < Y.body.size)
    (same : ∀ j i, Y.pin j i z ↔ X.pin j i y)
    (cone : ∀ j, j < h+2 → ((z = 0 ∨ Y.body.E j 0 z) ↔ (y = 0 ∨ X.body.E j 0 y))) :
    (plant r Y).pin j i z ↔ (plant r X).pin j i y := by
  have a' : r.pos ≤ Y.n := n.symm ▸ a
  rcases Nat.lt_trichotomy i r.pos with t|rfl|t
  · rw [plant_before a t,plant_before a' t,same]
  · by_cases l : 0 < j ∧ j < h+2
    · rw [plant_at a l.1 l.2 v,plant_at a' l.1 l.2 w,source,source,n,same,cone _ l.2]
    exact iff_of_false
      (fun e => by have := ((plant r Y).dom e);omega)
      (fun e => by have := ((plant r X).dom e);omega)
  cases i with
  | zero => omega
  | succ i => rw [plant_after a (by omega),plant_after a' (by omega),same]

theorem Echo.plant (c : X.Echo Y p d s q) (l : 0 < p) (m : r.pos ≤ X.n) :
    (plant r X).Echo (plant r Y) p d s q := by
  have src := c.body.src
  have dst := c.body.dst
  refine ⟨by rw [plant_body,plant_body];exact c.body,
    by rw [plant_n (show r.pos ≤ Y.n by rw [c.n];exact m),plant_n m,c.n],?_,?_⟩
  · intro j i y b
    apply plant_links c.n m (by omega) (by omega) (fun _ _ => c.keep _ _ _ b)
    intro j u
    by_cases v : y = 0
    · simp [v]
    rw [c.body.keep _ _ _ u (by omega) b]
  intro j i k y a b
  have hi := loc_hi a b p
  have lo := loc_lo p d k y
  apply plant_links c.n m (by omega) (by omega) (fun _ _ => c.past _ _ _ _ a b)
  intro j u
  rw [c.body.past _ _ _ _ u l a b]
  simp only [show loc p d k y ≠ 0 by omega,show p+y ≠ 0 by omega]

theorem Echo.op (c : X.Echo Y p d s q) (l : 0 < p) (o : Op a b t) (n : ar X = a) :
    ∃ z, 0 < z ∧ (t.use X).Echo (t.use Y) z d s q := by
  induction o generalizing p X Y with
  | pass => exact ⟨_,l,c⟩
  | @extra a r b => exact ⟨_,l,c.plant l (show r.pos ≤ ar X by omega)⟩
  | @add a Z _ => exact ⟨_,by omega,c.left Z⟩
  | chain f _ ih jh =>
    obtain ⟨z,u,w⟩ := ih c l n
    exact jh w u (f.arity n)

end Piece
end Frame
