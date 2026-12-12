import PivotCongruence

/-! A substitution and realizers for every occurrence of an input
sequent. Reading an absent index supplies the harmless truth 0 = 0. -/
namespace FiniteCopy
open Formula

def ValueAt (R : Arithmetic) (k : ScopeLimit) (Γ : Sequent) (a : Signed) : Type :=
  match a.side with
  | .left => Force R k Γ a.formula
  | .right => Deny R k Γ a.formula

def Feed (R : Arithmetic) (k : ScopeLimit) (Γ Ξ : Sequent) (s : Ren) :=
  ∀ a ∈ Ξ, ValueAt R k Γ (a.act s)

def Resolves (R : Arithmetic) (k : ScopeLimit) (Ξ : Sequent) :=
  ∀ Γ s, Feed R k Γ Ξ s → Low R k Γ

variable {R : Arithmetic} {k : ScopeLimit} {Γ Δ Θ Ξ : Sequent} {s t : Ren}
  {A B : Source} {x y : Term} {u v : Signed}

def ValueAt.move (a : ValueAt R k Γ u) (p : Slice Γ Δ s) : ValueAt R k Δ (u.act s) := by
  rcases u with ⟨_|_,A⟩
  · exact Force.move a p
  exact Deny.move a p

def Feed.move (v : Feed R k Γ Ξ s) (p : Slice Γ Δ t) : Feed R k Δ Ξ (s.comp t) :=
  fun a h => by
    rw [←Signed.act_twice]
    exact (v a h).move p

def Feed.add (v : Feed R k Γ Ξ s) (a : Signed) : Feed R k (a::Γ) Ξ s := by
  have e := v.move ((Slice.refl Γ).add a)
  rw [Sub.identity_right] at e
  exact e

def Signed.lower (a : Signed) := a.act (Sub.put .dummy unity)

theorem Signed.original (h : u ∈ Ξ.lift) : u.lower ∈ Ξ ∧ u.lower.up = u := by
  obtain ⟨a,q,rfl⟩ := List.mem_map.mp h
  rw [lower,Signed.act_put,Signed.act_id]
  exact ⟨q,rfl⟩

def Feed.lift (v : Feed R k Γ Ξ s) : Feed R k Γ.lift Ξ.lift s.lift := by
  intro a h
  have l := Signed.original h
  rw [←l.2,Signed.act_raise]
  exact (v _ l.1).move (Slice.under _)

def Feed.bind (v : Feed R k Γ Ξ s) (p : Slice Γ Δ t) (q : PairArg Unit) :
    Feed R k Δ Ξ.lift (Sub.put q (s.comp t)) := by
  intro a h
  have l := Signed.original h
  rw [←l.2,Signed.act_put]
  exact v.move p _ l.1

def Feed.head (v : Feed R k Γ (u::Ξ) s) : ValueAt R k Γ (u.act s) :=
  v u List.mem_cons_self

def Feed.tail (v : Feed R k Γ (u::Ξ) s) : Feed R k Γ Ξ s :=
  fun _ h => v _ (List.mem_cons_of_mem _ h)

def Feed.cons (v : Feed R k Γ Ξ s) (p : ValueAt R k Γ (u.act s)) : Feed R k Γ (u::Ξ) s :=
  fun a h => if e : a = u then e.symm ▸ p else v a ((List.mem_cons.mp h).resolve_left e)

def Feed.left (v : Feed R k Γ Ξ s) (a : Force R k Γ (A.sub s)) :
    Feed R k Γ (lhs A::Ξ) s := v.cons a

def Feed.right (v : Feed R k Γ Ξ s) (a : Deny R k Γ (A.sub s)) :
    Feed R k Γ (rhs A::Ξ) s := v.cons a

def Feed.firstL (v : Feed R k Γ (lhs A::Ξ) s) : Force R k Γ (A.sub s) := v.head
def Feed.firstR (v : Feed R k Γ (rhs A::Ξ) s) : Deny R k Γ (A.sub s) := v.head

theorem Sequent.origin {i : List Nat} (h : u ∈ Ξ.pick i) : u ∈ Ξ ∨ u = lhs truth := by
  obtain ⟨j,_,e⟩ := List.mem_map.mp h
  cases l : Ξ[j]? with
  | none => exact Or.inr (by rw [l] at e; exact e.symm)
  | some v =>
    rw [l] at e
    have ev : v = u := e
    exact Or.inl (ev ▸ List.mem_iff_getElem?.mpr ⟨j,l⟩)

def Feed.pick (v : Feed R k Γ Ξ s) (is : List Nat) : Feed R k Γ (Ξ.pick is) s := by
  intro a h
  by_cases e : a ∈ Ξ
  · exact v a e
  have eq := (Sequent.origin h).resolve_left e
  rw [eq]
  exact Force.fromAtom (A := truth) rfl (.refl _)

def Feed.self (Γ : Sequent) (b : ∀ a ∈ Γ, a.formula.rank+1 ≤ k.budget+2) : Feed R k Γ Γ unity := by
  rintro ⟨_|_,A⟩ h
  · rw [Signed.act_id]
    exact (reflectSmall R k A (b _ h)).left h
  rw [Signed.act_id]
  exact (reflectSmall R k A (b _ h)).right h

def Resolves.close (v : Resolves R k Γ) (b : ∀ a ∈ Γ, a.formula.rank+1 ≤ k.budget+2) : Tiny R k Γ :=
  (v Γ unity (Feed.self Γ b)).get

end FiniteCopy
