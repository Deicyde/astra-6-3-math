import FrameAppend
import FrameBare

namespace Frame.Piece
open Panel

variable {h j x y p d s q : Nat} {X Y : Piece h} {A B : Panel h}

theorem push_top (X : Piece h) (e : A.Top p s) :
    (X.push A).body.Top (X.body.size+p) s := by
  rw [push_body]
  exact e.join _ (fun _ _ _ _ b => Nat.le_trans (Nat.le_of_eq b.2) (Nat.zero_le s))

theorem push_quiet (X : Piece h) (l : 0 < A.size) (b : A.Quiet) :
    (X.push A).body.Top 0 0 := by
  have k := X.pos
  have m := (bare_push X l).long
  have last : ∀ j x, (X.push A).body.E j x ((X.push A).body.size-1) → x = 0 ∧ j = 0 := by
    intro j x e
    have c := ((X.push A).body.dom e).1
    rw [push_size,push_body,show X.body.size+A.size-1=X.body.size+(A.size-1) by omega] at e
    rcases Panel.split x X.body.size with d|⟨x,rfl⟩
    · rw [across _ c d (by omega)] at e;exact e
    rw [right] at e
    exact False.elim (b e)
  exact ⟨(X.push A).root (by omega) (by omega),fun {_ _} e => Nat.le_of_eq (last _ _ e).2,
    fun {_} e => Nat.le_of_eq (last _ _ e).1⟩

theorem push_drop (X : Piece h) (n : 0 < A.size) :
    (X.push A).body.drop = (X.push A.drop).body := by
  rw [push_body,push_body,drop_join X.body n]

theorem win_push (u : X.body.Win) (t : A.Win) : (X.push A).body.Win := by
  induction t with
  | intro A _ ih =>
    by_cases n : 0 < A.size
    · rcases A.classify with k|⟨p,s,top⟩
      · have m := (bare_push X n).long
        have w : (X.push A).body.drop.Win := by
          rw [push_drop X n];exact ih _ (.delete n)
        apply (push_quiet X n k).win (d:=(X.push A).body.size-1) (by omega)
        exact repeats (by omega) (by omega) w
      have v := top.bound
      have m : A.size = p+(A.size-1-p)+1 := by omega
      apply (push_top X top).win (d:=A.size-1-p) (by rw [push_size];omega)
      intro q
      obtain ⟨B,r⟩ := echo_exists m (by omega) s q
      exact ⟨_,(push_echo X r).body,ih B (.more top r)⟩
    rw [push_empty X (by omega)];exact u

theorem pair_drop (Y X : Piece h) (n : 0 < A.size) :
    (Y.pair (X.push A)).body.drop = (Y.pair (X.push A.drop)).body := by
  have a : (X.push A).pin = (X.push A.drop).pin := by
    funext j i y
    rw [push_pin,push_pin]
  rw [pair_body,pair_body,drop_join _ (X.push A).pos,push_drop X n,a]

theorem pair_pin_drop (Y X : Piece h) (A : Panel h) :
    (Y.pair (X.push A)).pin = (Y.pair (X.push A.drop)).pin := by
  funext j i y
  rcases Panel.split y Y.body.size with m|⟨y,rfl⟩
  · rw [pair_left _ m,pair_left _ m]
  by_cases a : i < Y.n
  · rw [pair_right _ a,pair_right _ a,push_pin,push_pin]
  apply propext;exact iff_of_false (no_pin (by rw [pair_n];omega)) (no_pin (by rw [pair_n];omega))

end Frame.Piece
