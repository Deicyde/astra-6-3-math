import PivotScope

/-! A budget k allows only atomic cuts, and k+2 reference rows.
Comprehension at rank d costs d+1 units of this budget. -/
namespace FiniteCopy

/-- Only comprehension instances contribute to this statistic. -/
def Proof.demand : Proof → Nat
  | .ident .. | .refl .. | .defn .. | .zero .. | .inj .. => 0
  | .select _ _ p | .negR _ _ _ p | .subst _ _ _ _ _ p => p.demand
  | .cut _ _ p q | .negL _ _ _ _ p q => max p.demand q.demand
  | .comp _ D p => max (D.rank+1) p.demand
  | .ind _ _ _ b s g => max b.demand (max s.demand g.demand)

def Proof.cutRank : Proof → Nat
  | .ident .. | .refl .. | .defn .. | .zero .. | .inj .. => 0
  | .select _ _ p | .negR _ _ _ p | .comp _ _ p | .subst _ _ _ _ _ p => p.cutRank
  | .cut _ A p q => max A.rank (max p.cutRank q.cutRank)
  | .negL _ _ _ _ p q => max p.cutRank q.cutRank
  | .ind _ _ _ b s g => max b.cutRank (max s.cutRank g.cutRank)

/-- Residual identities and equality transports have atomic matrices. -/
def Proof.atomicUse : Proof → Bool
  | .ident _ A => decide (A.rank = 0)
  | .subst _ _ A _ _ p => decide (A.rank = 0) && p.atomicUse
  | .refl .. | .defn .. | .zero .. | .inj .. => true
  | .select _ _ p | .negR _ _ _ p | .comp _ _ p => p.atomicUse
  | .cut _ _ p q | .negL _ _ _ _ p q => p.atomicUse && q.atomicUse
  | .ind _ _ _ b s g => b.atomicUse && s.atomicUse && g.atomicUse

structure Tiny (R : Arithmetic) (k : ScopeLimit) (Γ : Sequent) where
  raw : Proof
  ok : raw.check R = true
  endAt : raw.conclusion R = Γ
  cost : raw.rows ≤ k.budget+2
  atomic : raw.cutRank = 0
  simple : raw.atomicUse = true
  within : raw.within k

def Low (R : Arithmetic) (k : ScopeLimit) (Γ : Sequent) := ∀ s, Tiny R k (Γ.act s)

variable {R : Arithmetic} {k : ScopeLimit} {Γ Δ : Sequent} {a : Signed} {s : Ren}
  {A B : Source} {x y : Term}

theorem Tiny.accepted (p : Tiny R k Γ) : p.raw.accepts R Γ = true := by
  simp only [Proof.accepts,p.ok,p.endAt,decide_eq_true_eq,Bool.and_eq_true,and_self]

def Sequent.whereAt (a : Signed) : Sequent → Nat
  | [] => 0
  | u :: us => if a=u then 0 else whereAt a us + 1

theorem Sequent.find_at (h : a ∈ Γ) : Γ[Γ.whereAt a]?.getD (lhs .truth) = a := by
  induction Γ with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons u us ih =>
    rw [whereAt]
    split
    · next e => rw [e];rfl
    next e => exact ih ((List.mem_cons.mp h).resolve_left e)

def Sequent.indices (Γ Δ : Sequent) := Γ.map (fun a => Δ.whereAt a)

theorem Sequent.arranged (s : Γ ⊆ Δ) : Δ.pick (Γ.indices Δ) = Γ := by
  induction Γ with
  | nil => rfl
  | cons u us ih =>
    change Δ[Δ.whereAt u]?.getD (lhs .truth) :: Sequent.pick Δ (Sequent.indices us Δ) = _
    rw [find_at (s List.mem_cons_self),ih (fun _ m => s (List.mem_cons_of_mem _ m))]

def Tiny.enlarge (p : Tiny R k Γ) (w : Γ ⊆ Δ) : Tiny R k Δ :=
  ⟨.select Δ (Γ.indices Δ) p.raw,by
    simp only [Proof.check,p.ok,p.endAt,Sequent.arranged w,Bool.and_eq_true,
      decide_eq_true_eq,and_self],rfl,p.cost,p.atomic,p.simple,p.within⟩

def Low.get (p : Low R k Γ) : Tiny R k Γ := by
  have b := p unity
  rw [Sequent.act_id] at b
  exact b

def Low.sub (p : Low R k Γ) (s : Ren) : Low R k (Γ.act s) := by
  intro t
  rw [Sequent.act_twice]
  exact p _

def Low.weaken (p : Low R k Γ) (w : Γ ⊆ Δ) : Low R k Δ :=
  fun s => (p s).enlarge (by
    intro a h
    obtain ⟨u,v,rfl⟩ := List.mem_map.mp h
    exact List.mem_map_of_mem (w v))

def Low.move (p : Low R k Γ) (q : Slice Γ Δ s) : Low R k Δ :=
  (p.sub s).weaken q.project

def Low.contract (p : Low R k (a::Γ)) (h : a ∈ Γ) : Low R k Γ :=
  p.weaken (by
    intro v w
    rcases List.mem_cons.mp w with rfl|l
    · exact h
    exact l)

def Tiny.leftRight (A : Source) (Γ : Sequent) (h : A.rank = 0) : Tiny R k (lhs A :: rhs A :: Γ) :=
  ⟨.ident Γ A,rfl,rfl,Nat.zero_le _,rfl,by simp [Proof.atomicUse,h],trivial⟩

def Low.leftRight (A : Source) (Γ : Sequent) (h : A.rank = 0) : Low R k (lhs A :: rhs A :: Γ) :=
  fun s => Tiny.leftRight (A.sub s) (Γ.act s) (by rwa [Formula.rank_sub])

def Low.id (z : A.rank = 0) (l : lhs A ∈ Γ) : Low R k (rhs A :: Γ) :=
  (Low.leftRight A [] z).weaken (by
    intro a h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact List.mem_cons_of_mem _ l
    exact List.mem_cons_self)

def Low.eqCut (p : Low R k (rhs (.eqn x y) :: Γ)) (q : Low R k (lhs (.eqn x y) :: Γ)) :
    Low R k Γ := by
  intro s
  let a := p s
  let b := q s
  let C : Source := .eqn (x.sub s.num) (y.sub s.num)
  refine ⟨.cut (Γ.act s) C a.raw b.raw,?_,rfl,?_,?_,?_,⟨a.within,b.within⟩⟩
  · simp only [Proof.check,a.ok,b.ok,a.endAt,b.endAt,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨trivial,rfl⟩,trivial,rfl⟩
  · exact Nat.max_le.mpr ⟨Nat.add_le_add_right (Nat.zero_le _) _,Nat.max_le.mpr ⟨a.cost,b.cost⟩⟩
  · simp only [Proof.cutRank,a.atomic,b.atomic]
    rfl
  simp [Proof.atomicUse,a.simple,b.simple]

end FiniteCopy
