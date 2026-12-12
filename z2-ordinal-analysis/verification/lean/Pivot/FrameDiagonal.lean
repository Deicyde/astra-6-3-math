import FrameFinish

/-! From a chain of mutually agreeing labels to the full diagonal.
The graph termination proof here does not import any previous
ordinal representation or any external termination theorem. -/
namespace Frame
open Panel Piece Places Sites

def Piece.point (h a : Nat) : Piece h where
  body := Panel.blank h 1
  n := a
  pin := fun j i y => 0 < j ∧ j < h+2 ∧ i < a ∧ y < 1
  pos := Nat.zero_lt_succ _
  root := by intro y l v;change y < 1 at v;omega
  dom := fun {_ _ _} e => e
  first := fun {_} e => ⟨by omega,by omega,e,by omega⟩

def Piece.diag (h : Nat) : Nat → Nat → Piece h
  | a, 0 => point h a
  | a, m+1 => (point h a).pair (diag h (a+1) m)

theorem Piece.diag_size (h a m : Nat) : (diag h a m).body.size = m+1 := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [diag,pair_size,ih]
    change 1+(m+1)=m+1+1;omega

theorem Piece.diag_full {h a i j y m : Nat} (l : i < a) (p : 0 < j) (u : j < h+2)
    (b : y < m+1) : (diag h a m).pin j i y := by
  induction m generalizing a y with
  | zero => exact ⟨p,u,l,b⟩
  | succ m ih =>
    rw [diag]
    rcases Panel.split y (point h a).body.size with g|⟨y,rfl⟩
    · exact (pair_left _ g).mpr ⟨p,u,l,g⟩
    change 1+y < _ at b
    exact (pair_right _ (show i < (point h a).n from l)).mpr (ih (by omega) (by omega))

theorem Piece.diag_edge {h j x y m : Nat} (a : Nat) (p : j < h+2)
    (l : x < y) (b : y < m+1) : (diag h a m).body.E j x y := by
  induction m generalizing a x y with
  | zero => omega
  | succ m ih =>
    rw [diag,pair_body]
    rcases Panel.split y 1 with g|⟨y,rfl⟩
    · omega
    rcases Panel.split x 1 with u|⟨x,rfl⟩
    · change (Panel.join (point h a).body _ _).E j x ((point h a).body.size+y)
      rw [across _ p (show x < (point h a).body.size from u) (by rw [diag_size];omega)]
      refine ⟨by omega,?_⟩
      by_cases z : j = 0
      · exact .inl z
      exact .inr (diag_full (Nat.lt_succ_self _) (by omega) p (by omega))
    change (Panel.join (point h a).body _ _).E j ((point h a).body.size+x) ((point h a).body.size+y)
    rw [right]
    exact ih (a+1) (by omega) (by omega)

theorem Piece.diag_view (h a m : Nat) :
    (diag h a m).body = view h (FiniteCopy.Graph.clique (h+2) m) := by
  apply Panel.ext (by rw [diag_size];rfl)
  intro j x y b k t
  rw [diag_size] at t
  rw [view_edge b,FiniteCopy.Graph.clique_edge]
  exact iff_of_true (diag_edge a b k t) ⟨k,by omega,by omega⟩

variable {L : Type} [Sites L] {h : Nat} {R : Levels L} {C : Table L (Piece h)}
  {u v e : World L} {A B : L}

/-- A finite chronological chain whose labels agree in every
color at least two. No agreement is required in colors 0 and 1. -/
inductive Tower (h : Nat) (R : Levels L) : World L → Prop where
  | nil : Tower h R []
  | up {w : World L} {A : L} (t : Tower h R w) (a : Above A w)
      (g : ∀ ⦃i M j⦄, AtPos w i M → 2 ≤ j → j < h+2 → R j M A) :
      Tower h R (A::w)

theorem Tower.ordered (t : Tower h R u) : Orderly u := by
  induction t with
  | nil => trivial
  | up _ a _ ih => exact ⟨a,ih⟩

theorem Tower.ok (t : Tower h R (A::u)) : WorldOK (A::u) := ⟨by simp,t.ordered⟩

theorem Tower.pop (t : Tower h R (A::u)) : Tower h R u := by cases t;assumption

theorem Tower.early (t : Tower h R (reach u e)) : Tower h R u := by
  induction e generalizing u with
  | nil => exact t
  | cons A e ih => exact (ih (u:=A::u) t).pop

theorem Tower.point (t : Tower h R (A::u)) : Vertex R (A::u) (Piece.point h u.length) := by
  cases t with
  | up _ _ g =>
    refine ⟨rfl,rfl,?_⟩
    intro i M j k p w
    exact g (k.remove w.2.2.1) p w.2.1

theorem Tower.diag (t : Tower h R (reach u (A::e))) (d : System good C)
    (m : Mirrors R C) (c : Coherent h R) :
    C (A::u) (Piece.diag h u.length e.length) := by
  induction e generalizing A u with
  | nil => exact m.all d c t.ok t.point
  | cons B e ih =>
    have l : Tower h R (B::A::u) := Tower.early (e:=e) t
    have b := m.singles d c l.pop.ok l.pop.point
    exact b.above d l.ok (by simp) (ih (u:=A::u) (A:=B) t)

theorem Tower.diagonal (t : Tower h R (reach [] (A::e))) (d : System good C)
    (m : Mirrors R C) (c : Coherent h R) :
    (view h (FiniteCopy.Graph.clique (h+2) e.length)).Win := by
  have x := t.diag d m c
  have o : WorldOK [A] := ⟨by simp,trivial,trivial⟩
  have y := (d.now o x).base rfl
  rw [←Piece.diag_view h 0]
  exact y

theorem Tower.fromReflection (t : Tower h R (reach [] (A::e))) (c : Coherent h R)
    (m : Mirrors R (values (Piece.good (h:=h)))) :
    (view h (FiniteCopy.Graph.clique (h+2) e.length)).Win :=
  t.diagonal (values_system _) m c

end Frame
