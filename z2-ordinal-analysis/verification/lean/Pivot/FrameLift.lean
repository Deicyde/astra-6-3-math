import FramePhysical

/-! Behavioral identities for adding an unchanged initial segment
before a copy. Conditions concern only the edges across the seam. -/
namespace Frame
namespace Panel
variable {h j x y p d s q : Nat} {A B C : Panel h} {f g : Ink}

theorem Top.join (t : A.Top p s) (B : Panel h)
    (b : ∀ j x, j < h+2 → x < B.size → f j x (A.size-1) → j ≤ s) :
    (B.join A f).Top (B.size+p) s := by
  have v := t.bound
  have e : (B.join A f).size-1 = B.size+(A.size-1) := by rw [join_size];omega
  refine ⟨by rw [e,right];exact t.edge,?_,?_⟩
  · intro j x k
    have l := ((B.join A f).dom k).1
    rw [e] at k
    rcases split x B.size with m|⟨x,rfl⟩
    · rw [across _ l m (by omega)] at k
      exact b j x l m k
    rw [right] at k
    exact t.high k
  intro x k
  rw [e] at k
  rcases split x B.size with m|⟨x,rfl⟩
  · omega
  rw [right] at k
  exact Nat.add_le_add_left (t.near k) _

theorem Echo.join (t : A.Echo B p d s q) (C : Panel h)
    (low : ∀ j x y, j < h+2 → x < C.size → y < p → (g j x y ↔ f j x y))
    (rest : ∀ j x i y, j < h+2 → x < C.size → i ≤ q → y < d →
      (g j x (loc p d i y) ↔ f j x (p+y))) :
    (C.join A f).Echo (C.join B g) (C.size+p) d s q := by
  have m := t.src
  have n := t.dst
  have h1 := t.pos
  have big : p+d ≤ B.size := by rw [n,Nat.mul_succ];omega
  refine ⟨h1,by rw [join_size];omega,by rw [join_size];omega,?_,?_,?_,?_⟩
  · intro j x y l xy k
    rcases split y C.size with u|⟨y,rfl⟩
    · rw [left _ _ u,left _ _ u]
    rcases split x C.size with v|⟨x,rfl⟩
    · rw [across _ l v (by omega),across _ l v (by omega),low _ _ _ l v (by omega)]
    rw [right,right,t.keep _ _ _ l (by omega) (by omega)]
  · intro j x i y l u a b
    have hi := loc_hi a b p
    rw [loc_add,Nat.add_assoc C.size p y]
    rcases split x C.size with v|⟨x,rfl⟩
    · rw [across _ l v (by omega),across _ l v (by omega),rest _ _ _ _ l v a b]
    rw [right,right,t.past _ _ _ _ l (by omega) a b]
  · intro j i x y l a b c
    rw [loc_add,loc_add,Nat.add_assoc C.size p x,Nat.add_assoc C.size p y,
      right,right,t.inside _ _ _ _ l a b c]
  intro j i k x y l a b u v
  rw [loc_add,loc_add,Nat.add_assoc C.size p x,Nat.add_assoc C.size p d,
    Nat.add_assoc C.size p y,right,right,right,t.cross _ _ _ _ _ l a b u v]

theorem Echo.sum (t : A.Echo B p d s q) (C : Panel h) :
    (C.sum A).Echo (C.sum B) (C.size+p) d s q :=
  t.join C (by intros;rfl) (by intros;rfl)

theorem Top.sum (a : A.Top p s) (C : Panel h) :
    (C.sum A).Top (C.size+p) s :=
  a.join C (fun _ _ _ _ g => False.elim g)

theorem drop_join (C : Panel h) (n : 0 < A.size) (f : Ink) :
    (C.join A f).drop = C.join A.drop f := by
  apply join_ext
  · simp;omega
  · intro j x y m
    rw [drop_in (by rw [join_size];omega),left _ _ m]
  · intro j x y m
    rw [drop_size] at m
    rw [drop_in (by rw [join_size];omega),right,drop_in m]
  intro j x y l u m
  rw [drop_size] at m
  rw [drop_in (by rw [join_size];omega),across _ l u (by omega)]

theorem Win.sum (x : C.Win) (y : A.Win) : (C.sum A).Win := by
  induction y with
  | intro A _ ih =>
    by_cases n : 0 < A.size
    · rcases A.classify with k|⟨p,s,t⟩
      · have quiet : (C.sum A).Quiet := by
          intro j i e
          have l := ((C.sum A).dom e).1
          rw [sum_size,show C.size+A.size-1=C.size+(A.size-1) by omega,Panel.sum] at e
          rcases split i C.size with u|⟨i,rfl⟩
          · rw [across _ l u (by omega)] at e
            exact e
          rw [right] at e
          exact k e
        apply quiet_win quiet
        rw [Panel.sum,drop_join C n]
        exact ih _ (.delete n)
      have v := t.bound
      have m : A.size = p+(A.size-1-p)+1 := by omega
      apply (t.sum C).win (d:=A.size-1-p) (by rw [sum_size];omega)
      intro q
      obtain ⟨B,r⟩ := echo_exists m (by omega) s q
      exact ⟨_,r.sum C,ih B (.more t r)⟩
    rw [Panel.sum,join_empty _ (by omega)]
    exact x

end Panel
end Frame
