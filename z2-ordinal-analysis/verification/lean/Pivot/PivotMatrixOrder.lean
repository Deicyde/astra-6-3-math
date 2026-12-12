import PivotPacket

/-! Padded lexicographic comparison of the actual arrays, independent
of a presentation by edges. -/
namespace FiniteCopy.Matrix
open Graph YesMetaZFC.BMS

def value (M : BMSArray) (y j : Nat) := (entry? M y j).getD 0

def Lex (M N : BMSArray) :=
  ∃ c, c < N.length ∧
   (∀ y, y < c → y < M.length ∧ ∀ j, value M y j = value N y j) ∧
   (M.length ≤ c ∨ (c < M.length ∧ ∃ r,
    (∀ j, j < r → value M c j = value N c j) ∧ value M c r < value N c r))

theorem Lex.irrefl {M : BMSArray} (p : Lex M M) : False := by
  obtain ⟨c,l,_,e|⟨_,_,_,lt⟩⟩ := p <;> omega

theorem Lex.empty (M : BMSArray) (ne : M ≠ []) : Lex [] M :=
  ⟨0,List.length_pos_iff.mpr ne,fun y l => (Nat.not_lt_zero y l).elim,.inl (Nat.le_refl _)⟩

theorem Lex.right {M N : BMSArray} (p : Lex M N) : N ≠ [] := by
  obtain ⟨c,l,_⟩ := p
  exact List.length_pos_iff.mp (Nat.lt_of_le_of_lt (Nat.zero_le c) l)

variable {A B G : Graph} {M N : BMSArray} {x y h k : Nat}

theorem Display.val (d : Display G h M) (l : y ≤ G.last) (j : Nat) :
    value M y j = G.depth (j+1) y := by
  by_cases jh : j < h
  · rw [value,d.entry l jh]; rfl
  obtain ⟨c,e,p⟩ := d.read _ l
  have no : c[j]? = none := List.getElem?_eq_none (by rw [p.1]; omega)
  rw [value,depth_zero d.colors (show h < j+1 by omega),entry?,e]
  simp only [Option.bind_some,no,Option.getD_none]

theorem Display.ne (d : Display G h M) : M ≠ [] :=
  List.length_pos_iff.mp (by rw [d.width]; omega)

theorem Shows.ne (d : Shows G M) : M ≠ [] := d.choose_spec.ne

theorem lex_of_below (f : A.Forest) (g : B.Forest) (a : Display A h M) (b : Display B k N)
    (lt : A.Below B) : Lex M N := by
  obtain ⟨c,l,p,q⟩ := lt
  refine ⟨c,by rw [b.width]; omega,?_,?_⟩
  · intro y yc
    obtain ⟨le,eq⟩ := p y yc
    exact ⟨by rw [a.width]; omega,fun j => by rw [a.val le,b.val (by omega),eq]⟩
  rcases q with fin|⟨le,r,eq,drop⟩
  · exact .inl (by rw [a.width]; omega)
  cases r with
  | zero =>
    rw [f.order_depth le,g.order_depth l] at drop
    exact False.elim (Nat.lt_irrefl _ drop)
  | succ r =>
    refine .inr ⟨by rw [a.width]; omega,r,?_,by rw [a.val le,b.val l]; exact drop⟩
    intro j jl
    rw [a.val le,b.val l,eq _ (Nat.succ_lt_succ jl)]

theorem below_of_lex (f : A.Forest) (g : B.Forest) (a : Display A h M) (b : Display B k N)
    (lt : Lex M N) : A.Below B := by
  obtain ⟨c,l,p,q⟩ := lt
  rw [b.width] at l
  have cb := Nat.le_of_lt_succ l
  refine ⟨c,cb,?_,?_⟩
  · intro y yc
    obtain ⟨le,eq⟩ := p y yc
    rw [a.width] at le
    have ya := Nat.le_of_lt_succ le
    have yb : y ≤ B.last := by omega
    refine ⟨ya,?_⟩
    rintro (_|j)
    · rw [f.order_depth ya,g.order_depth yb]
    rw [←a.val ya,←b.val yb,eq]
  rcases q with fin|⟨le,r,eq,drop⟩
  · rw [a.width] at fin
    exact .inl fin
  rw [a.width] at le
  have ca := Nat.le_of_lt_succ le
  refine .inr ⟨ca,r+1,?_,by rw [←a.val ca,←b.val cb]; exact drop⟩
  rintro (_|j) jl
  · rw [f.order_depth ca,g.order_depth cb]
  rw [←a.val ca,←b.val cb,eq _ (Nat.lt_of_succ_lt_succ jl)]

theorem shows_iff (f : A.Forest) (g : B.Forest) (a : Shows A M) (b : Shows B N) :
    Lex M N ↔ A.Below B :=
  ⟨below_of_lex f g a.choose_spec b.choose_spec,lex_of_below f g a.choose_spec b.choose_spec⟩

def play (M : BMSArray) (w : List Nat) := w.foldl YesMetaZFC.BMS.expand M

theorem play_cons (M : BMSArray) (i : Nat) (u : List Nat) :
    play M (i::u) = play (expand M i) u := rfl

theorem play_append (M : BMSArray) (u v : List Nat) :
    play M (u++v) = play (play M u) v := List.foldl_append

theorem play_nil (u : List Nat) : play [] u = [] := by
  induction u with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem Shows.path {u : List Nat} (d : Shows G M) (f : G.Forest) (p : G.Path u A) :
    Shows A (play M u) := by
  induction p generalizing M with
  | nil => exact d
  | cons n _ ih => exact ih (d.choose_spec.native f n) (n.forest f)

theorem from_seed {u : List Nat} (p : (Graph.seed h).Path u A) :
    Shows A (play (YesMetaZFC.BMS.seed h) u) :=
  Shows.path ⟨h,seed_display h⟩ (clique_forest _ _) p

end FiniteCopy.Matrix
