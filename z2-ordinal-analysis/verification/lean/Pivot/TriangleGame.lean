import TrianglePlacement

/-! Free copying on all nonempty graphs. Every positive edge into
the last vertex may serve as pivot. The last vertex may always be
deleted. A deletion ignores the digit. -/
namespace FiniteCopy.Graph

inductive Free : Graph → Nat → Graph → Prop where
  | copy {G F : Graph} {a r q : Nat} (pos : 0 < r) (hit : G.Edge r a G.last)
      (dig : 0 < q) (size : F.last+1 = G.last + (G.last-a)*q)
      (edges : F.Same (G.copy a r F.last)) : Free G q F
  | drop {G F : Graph} {q : Nat} (size : F.last + 1 = G.last)
      (edges : F.Initial G) : Free G q F

def FreeLt (F G : Graph) : Prop := ∃ q, G.Free q F

inductive Walk : Graph → List Nat → Graph → Prop where
  | nil (G : Graph) : Walk G [] G
  | cons {G F B : Graph} {q : Nat} {u : List Nat} :
      Free G q F → Walk F u B → Walk G (q::u) B

structure Inside (G B : Graph) (f : Nat → Nat) : Prop where
  order : Rising G.last f
  lim : f G.last ≤ B.last
  keep : ∀ ⦃j x y⦄, G.Edge j x y → B.Edge j (f x) (f y)

def Subword (G B : Graph) : Prop := ∃ f, G.Inside B f

variable {G F B A H : Graph} {f g : Nat → Nat} {j x y h q r a t n : Nat}
  {u w : List Nat}

theorem Native.free (d : G.Native q F) : G.Free q F := by
  cases d with
  | delete s v => exact .drop s v
  | expand top p s v => exact .copy top.pos top.edge p s v

theorem Path.walk (p : G.Path u F) : G.Walk u F := by
  induction p with
  | nil => exact .nil _
  | cons d _ ih => exact .cons d.free ih

theorem Walk.append (p : G.Walk u F) (l : F.Walk w H) : G.Walk (u++w) H := by
  induction p with
  | nil => exact l
  | cons d _ ih => exact .cons d (ih l)

theorem Free.height (d : G.Free q F) (bd : G.Height h) : F.Height h := by
  cases d with
  | drop _ v => exact v.height bd
  | copy _ _ _ _ v => exact v.initial.height (bd.copy _ _ _)

theorem Inside.to_lim (p : G.Inside B f) (l : x ≤ G.last) : f x ≤ B.last :=
  Nat.le_trans (p.order.le l (Nat.le_refl _)) p.lim

theorem Inside.trans (p : G.Inside F f) (l : F.Inside B g) :
    G.Inside B (fun x => g (f x)) :=
  ⟨⟨fun _ _ x y => l.order.lt (p.order.lt x y) (p.to_lim y)⟩,
    l.to_lim p.lim,fun _ _ _ e => l.keep (p.keep e)⟩

theorem Inside.refl (G : Graph) : G.Inside G id :=
  ⟨⟨fun _ _ p _ => p⟩, Nat.le_refl _, fun _ _ _ e => e⟩

theorem Initial.inside (d : F.Initial G) : F.Inside G id :=
  ⟨⟨fun _ _ p _ => p⟩,d.length,fun _ _ _ e => (d.agree _ _ _ e.le_last).mp e⟩

theorem Inside.trim (p : G.Inside B f) : G.Inside (B.truncate (f G.last)) f := by
  refine ⟨p.order,Nat.le_refl _,?_⟩
  intro j x y e
  exact ((truncate_initial B p.lim).agree j _ _ (p.order.le e.le_last (Nat.le_refl _))).mpr
    (p.keep e)

theorem Height.clique (b : G.Height h) (l : G.last ≤ n) : G.Inside (clique h n) id :=
  ⟨⟨fun _ _ p _ => p⟩,l,fun _ _ _ e => clique_edge.mpr
    ⟨e.lt,Nat.le_trans e.le_last l,b e⟩⟩

theorem Inside.copy (p : G.Inside B f) (endpt : f G.last = B.last)
    (ab : a < G.last) (sz : t+1 = G.last+(G.last-a)*q)
    (big : n+1 = B.last+(B.last-f a)*q) (r : Nat) :
    (G.copy a r t).Inside (B.copy (f a) r n) (tile a G.last f) := by
  have le : tile a G.last f t ≤ n := by
    have z := tile_bound p.order ab (q:=q) (x:=t) (by omega)
    rw [endpt] at z
    omega
  have ord : Rising t (tile a G.last f) := ⟨fun _ _ l _ => tile_lt p.order ab l⟩
  refine ⟨ord,le,?_⟩
  intro j x y e
  have l := tile_lt p.order ab e.lt
  have k := Nat.le_trans (ord.le e.le_last (Nat.le_refl _)) le
  have loc : Local (f a) B.last (tile a G.last f x) (tile a G.last f y) ↔
      Local a G.last x y := by rw [←endpt];exact tile_local p.order ab _ _
  by_cases u : Local a G.last x y
  · apply (copy_local (loc.mpr u)).mpr
    refine ⟨l,k,?_⟩
    rw [←endpt,tile_old p.order ab,tile_old p.order ab]
    exact p.keep ((copy_local u).mp e).2.2
  obtain ⟨_,_,jr,xhit,over⟩ := (copy_cross u).mp e
  refine (copy_cross (mt loc.mp u)).mpr ⟨l,k,jr,?_,?_⟩
  · rw [←endpt,tile_old p.order ab]
    exact p.keep xhit
  rw [←endpt,tile_old p.order ab]
  exact over.imp (congrArg f) (fun z => p.keep z)

end FiniteCopy.Graph
