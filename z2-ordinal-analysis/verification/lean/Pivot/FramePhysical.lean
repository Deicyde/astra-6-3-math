import FrameGame
import PivotNative

/-! Conversion between the numerical graph game and the physical
panels. The auxiliary order at graph row zero has no panel color. -/
namespace Frame.Panel
open FiniteCopy FiniteCopy.Graph

def view (h : Nat) (G : Graph) : Panel h :=
  raw h (G.last+1) (fun j x y => G.Edge (j+1) x y)

variable {h j i k x y z p d s q : Nat} {A B : Panel h} {G H : Graph}

@[simp] theorem view_size (h : Nat) (G : Graph) : (view h G).size = G.last+1 := rfl

theorem view_edge (b : j < h+2) : (view h G).E j x y ↔ G.Edge (j+1) x y :=
  ⟨fun e => e.2.2.2,fun e => ⟨b,e.lt,Nat.lt_succ_of_le e.le_last,e⟩⟩

theorem view_same (h : Nat) (l : G.Same H) : view h G = view h H := by
  apply ext (by rw [view_size,view_size,l.last])
  intro j x y b _ _
  rw [view_edge b,view_edge b,l.edges]

theorem view_initial (h : Nat) (l : H.Initial G) (n : H.last+1=G.last) :
    view h H = (view h G).drop := by
  apply ext (by rw [view_size,drop_size,view_size,n];omega)
  intro j x y b _ m
  rw [view_size] at m
  rw [drop_in (by rw [view_size];omega),view_edge b,view_edge b,l.agree _ _ _ (by omega)]

theorem view_top (b : G.Height (h+2)) (a : G.Top p (s+1)) : (view h G).Top p s := by
  have w := b a.edge
  refine ⟨by rw [view_size,Nat.add_sub_cancel,view_edge (by omega)];exact a.edge,?_,?_⟩
  · intro j x e
    have r := ((view h G).dom e).1
    rw [view_size,Nat.add_sub_cancel,view_edge r] at e
    have := a.highest e;omega
  intro x e
  rw [view_size,Nat.add_sub_cancel,view_edge (by omega)] at e
  exact a.nearest e

theorem block_loc (l : G.last = p+d) (m : x < d) (i : Nat) :
    block p G.last (loc p d i x) = i := by
  rw [show loc p d i x = place p G.last i (p+x) by
    unfold loc place;rw [l,Nat.add_sub_cancel_left];omega]
  exact block_place (by omega) (by omega) _

theorem old_loc (l : G.last = p+d) (m : x < d) (i : Nat) :
    old p G.last (loc p d i x) = p+x := by
  rw [show loc p d i x = place p G.last i (p+x) by
    unfold loc place;rw [l,Nat.add_sub_cancel_left];omega]
  exact old_place (by omega) (by omega) _

theorem view_copy (l : G.last = p+d) (m : 0 < d)
    (a : z+1 = p+d*(q+1)) (h s : Nat) :
    (view h G).Echo (view h (G.copy p (s+1) z)) p d s q := by
  have less : p < G.last := by omega
  refine ⟨m,by rw [view_size,l],a,?_,?_,?_,?_⟩
  · intro j x y b xy u
    rw [view_edge b,view_edge b,copy_local (local_of_lt (by omega)),
      old_fixed less (by omega),old_fixed less (by omega)]
    have t : y ≤ z := by omega
    exact ⟨fun e => e.2.2,fun e => ⟨xy,t,e⟩⟩
  · intro j x i y b xp u v
    have hi := loc_hi u v p
    have lo := loc_lo p d i y
    rw [view_edge b,view_edge b,copy_local (local_of_lt xp),
      old_fixed less (by omega),old_loc l v]
    exact ⟨fun e => e.2.2,fun e => ⟨by omega,by omega,e⟩⟩
  · intro j i x y b u xy v
    have lt : x < d := by omega
    have hi := loc_hi u v p
    have locl : Local p G.last (loc p d i x) (loc p d i y) :=
      .inr (by rw [block_loc l lt,block_loc l v])
    have lo : loc p d i x < loc p d i y := by unfold loc;omega
    rw [view_edge b,view_edge b,copy_local locl,old_loc l lt,old_loc l v]
    exact ⟨fun e => e.2.2,fun e => ⟨lo,by omega,e⟩⟩
  intro j i k x y b ik u w v
  have hi := loc_hi u v p
  have lo := loc_lt ik w p y
  have notl : ¬Local p G.last (loc p d i x) (loc p d k y) := by
    rw [Local,block_loc l w,block_loc l v]
    have := loc_lo p d i x;omega
  rw [view_edge b,view_edge b,view_edge b,copy_cross notl,old_loc l w,old_loc l v,Over,l]
  have t : loc p d k y ≤ z := by omega
  simp only [lo,t,true_and,Nat.succ_lt_succ_iff,Nat.add_eq_left]

open Classical in
noncomputable def graph (A : Panel h) : Graph :=
  ⟨A.size-1,fun j x y => decide (j = 0 ∨ A.E (j-1) x y)⟩

theorem graph_last (A : Panel h) : A.graph.last = A.size-1 := rfl

theorem graph_edge : A.graph.Edge (j+1) x y ↔ A.E j x y := by
  simp only [Graph.Edge,graph,decide_eq_true_eq,Nat.succ_ne_zero,false_or,Nat.add_sub_cancel]
  exact ⟨fun e => e.2.2,fun e => by obtain ⟨_,l,m⟩ := A.dom e;exact ⟨l,by omega,e⟩⟩

theorem graph_height (A : Panel h) : A.graph.Height (h+2) := by
  intro j x y e
  cases j with
  | zero => omega
  | succ j =>
    rw [graph_edge] at e
    exact (A.dom e).1

theorem view_graph (n : 0 < A.size) : view h A.graph = A := by
  apply ext (by rw [view_size,graph_last];omega)
  intro j x y m _ _
  rw [view_edge m,graph_edge]

theorem echo_exists (l : A.size = p+d+1) (m : 0 < d) (s q : Nat) :
    ∃ B, A.Echo B p d s q := by
  have t : 0 < p+d*(q+1) := by rw [Nat.mul_succ];omega
  have u := view_copy (G:=A.graph) (q:=q) (z:=p+d*(q+1)-1)
    (by rw [graph_last,l,Nat.add_sub_cancel]) m (by omega) h s
  rw [view_graph (by omega)] at u
  exact ⟨_,u⟩

theorem classify (A : Panel h) : A.Quiet ∨ ∃ p s, A.Top p s := by
  by_cases r : ∃ j x, A.E j x (A.size-1)
  · obtain ⟨j,x,b⟩ := r
    have pos := (A.dom b).2.1
    have e : A.graph.Edge (j+1) x A.graph.last := graph_edge.mpr b
    have t := selected_top A.graph_height (by omega) e
    generalize A.graph.highest (h+2) = k at t
    cases k with
    | zero => have := t.pos;omega
    | succ k =>
      have v := view_top A.graph_height t
      rw [view_graph (by omega)] at v
      exact .inr ⟨_,_,v⟩
  exact .inl (fun {_ _} b => r ⟨_,_,b⟩)

theorem child_native (a : G.Height (h+2)) (f : G.Native q H) :
    Child (view h H) (view h G) := by
  cases f with
  | delete sz init =>
    rw [view_initial h init sz]
    exact .delete (by rw [view_size];omega)
  | @expand _ p r _ t _ sz eq =>
    cases r with
    | zero => have := t.pos;omega
    | succ s =>
      rw [view_same h eq]
      have b := t.edge.lt
      have n : G.last = p+(G.last-p) := by omega
      exact .more (view_top a t) (view_copy (q:=q) n (by omega) (by rw [Nat.mul_succ];omega) _ _)

end Frame.Panel
