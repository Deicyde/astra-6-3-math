import FrameRoot
import FrameStability

/-! At the lowest pivot, the new intervals have no links to one
another. They are siblings at the root of the same preceding term. -/
namespace Frame.Piece
open Places Panel

variable {h i j k x y p d s q : Nat} {X Y U V B' : Piece h} {A B : Panel h}

theorem sibling_n (Y X : Piece h) (q : Nat) : (siblings Y X q).n = Y.n := by
  induction q with
  | zero => rfl
  | succ _ ih => exact ih

theorem sibling_append (e : (Y.pair U).Echo B' Y.body.size d 0 q)
    (n : B'.n = Y.n) (v : V.body = U.body.drop) (r : V.pin = U.pin) :
    (Y.pair U).Echo (B'.pair V) Y.body.size d 0 (q+1) := by
  have size := e.body.src
  rw [pair_size] at size
  have l : V.body.size = d := by rw [v,drop_size];omega
  have z := e.body.dst
  have last : Y.body.size ≤ B'.body.size := by omega
  refine ⟨?_,by rw [pair_n,n,pair_n],?_,?_⟩
  · rw [pair_body]
    apply e.body.append l
    · intro j x y _ _ b
      rw [pair_body,right,v,drop_in (by omega)]
    · intro j x y m a b
      rw [pair_body,across _ m a (by omega),n,r]
    intro j i x y _ _ _ _
    have := loc_lo Y.body.size d i x
    have p0 := Y.pos
    exact iff_of_false (fun g => by have := g.1;omega) (fun g => by have := g.1;omega)
  · intro j i y b
    rw [pair_left _ (by omega),e.keep _ _ _ b]
  intro j i k y a b
  rcases Nat.eq_or_lt_of_le a with rfl|a
  · rw [e.body.loc_end]
    by_cases m : i < Y.n
    · rw [pair_right _ (by omega),pair_right _ m,r]
    exact iff_of_false (no_pin (by rw [pair_n];omega)) (no_pin (by rw [pair_n];omega))
  have u := Nat.le_of_lt_succ a
  rw [pair_left _ (e.body.loc_prev u b),e.past _ _ _ _ u b]

theorem sibling_echo (Y X : Piece h) (n : 0 < A.size) (q : Nat) :
    (Y.pair (X.push A)).Echo (siblings Y (X.push A.drop) (q+1))
      Y.body.size (X.push A.drop).body.size 0 q := by
  induction q with
  | zero =>
    change (Y.pair (X.push A)).Echo (Y.pair (X.push A.drop)) _ _ _ _
    refine ⟨?_,rfl,?_,?_⟩
    · rw [←pair_drop Y X n]
      apply echo_zero _ (X.push A.drop).pos
      rw [pair_size,push_size,push_size,drop_size];omega
    · intro j i y _
      rw [pair_pin_drop _ _ A]
    intro j i k y m _
    rw [show k=0 by omega,loc_zero,pair_pin_drop _ _ A]
  | succ q ih =>
    apply sibling_append ih (sibling_n _ _ _) (push_drop X n).symm
    funext j i y;rw [push_pin,push_pin]

def good (X : Piece h) := X.body.Win

theorem bottom_step (t : Test (Piece h)) (o : Op (ar Y) 0 t)
    (u : good (t.use (Y ⋈ X)))
    (f : ∀ B, Child B A → ∀ i, good (t.use (siblings Y (X.push B) (i+1)))) :
    good (t.use (Y ⋈ X.push A)) := by
  by_cases n : 0 < A.size
  · have b := bare_push X n
    rcases A.classify with k|⟨p,s,top⟩
    · have g := b.top (push_quiet X n k) Y
      apply (b.left Y).opWin g (by rw [Nat.add_zero];exact Y.pos)
        (d:=(X.push A.drop).body.size) o
      intro q
      rw [Nat.add_zero]
      exact ⟨_,sibling_echo Y X n q,f _ (.delete n) q⟩
    have z := top.bound
    have m : A.size = p+(A.size-1-p)+1 := by omega
    have y := Y.pos
    apply (b.left Y).opWin (b.top (push_top X top) Y) (by omega) (d:=A.size-1-p) o
    intro q
    obtain ⟨B,r⟩ := echo_exists m (by omega) s q
    exact ⟨_,(push_echo X r).left Y,f B (.more top r) 0⟩
  rw [push_empty X (by omega)]
  exact u

def bottom (h : Nat) : Bottom (good (h:=h)) (Panel h) where
  smaller := Panel.Child
  push := Piece.push
  shape := push_n
  commute _ _ _ e := plant_push e
  ground := fun {Z} m w => ⟨Z.body,w,fun X => pair_ground X m⟩
  root := fun {_ _} _ x a => win_push x a
  step := fun {_ _ t _} _ o u f => bottom_step t o u f

end Frame.Piece
