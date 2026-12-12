import FrameTwo
import PivotArrays

/-! Terminal game on the reference expansion. The digit can be
arbitrarily large. The empty array has no legal successors. -/
namespace Frame
open FiniteCopy Matrix YesMetaZFC.BMS

def K (h m : Nat) : BMSArray := (List.range m).map (fun x => List.replicate h x)

def Plays (N M : BMSArray) := M ≠ [] ∧ ∃ q, N = expand M q

def Terminates (M : BMSArray) := Acc Plays M

theorem empty : Terminates [] := .intro _ (fun _ b => False.elim (b.1 rfl))

theorem display_k (h m : Nat) : Display (Graph.clique h m) h (K h (m+1)) := by
  refine ⟨Graph.clique_height _ _,by rw [K,List.length_map,List.length_range];rfl,?_⟩
  intro y k
  change y ≤ m at k
  refine ⟨List.replicate h y,?_,List.length_replicate,?_⟩
  · rw [K,List.getElem?_map,List.getElem?_range] <;> first | rfl | omega
  intro j l
  have t : ∀ n, n ≤ y → (Graph.clique h m).tally (j+1) y n = n := by
    intro n
    induction n with
    | zero => intro;rfl
    | succ n ih =>
      intro u
      have z : (Graph.clique h m).Edge (j+1) n y := Graph.clique_edge.mpr ⟨u,k,l⟩
      rw [Graph.tally,if_pos z,ih (by omega)]
  rw [List.getElem?_replicate,if_pos l,Graph.depth,t y (Nat.le_refl _)]

theorem from_panel {h : Nat} {G : Graph} {M : BMSArray}
    (w : (Panel.view h G).Win) (height : G.Height (h+2))
    (f : G.Forest) (d : Shows G M) : Terminates M := by
  generalize eq : Panel.view h G = A at w
  induction w generalizing G M with
  | intro A _ ih =>
    apply Acc.intro
    rintro _ ⟨_,i,rfl⟩
    obtain ⟨_,d⟩ := d
    by_cases z : G.last = 0
    · rw [d.last f z];exact empty
    obtain ⟨H,j,p,b⟩ := d.next f (Nat.pos_of_ne_zero z) i
    have t := Panel.child_native height p
    rw [eq] at t
    exact ih _ t (p.height height) (p.forest f) b.shows rfl

theorem k_win {h m : Nat} (w : (Panel.view h (Graph.clique (h+2) m)).Win) :
    Terminates (K (h+2) (m+1)) :=
  from_panel w (Graph.clique_height _ _) (Graph.clique_forest _ _) ⟨_,display_k _ _⟩

theorem two_arrays (m : Nat) : Terminates (K 2 m) := by
  cases m with
  | zero => exact empty
  | succ m => exact k_win (two_rows m)

theorem Tower.arrays {L : Type} [Sites L] {h : Nat} {A : L} {e : List L} {R : Levels L}
    (t : Tower h R (reach [] (A::e))) (c : Coherent h R)
    (m : Mirrors R (values (Piece.good (h:=h)))) :
    Terminates (K (h+2) (e.length+1)) :=
  k_win (t.fromReflection c m)

end Frame
