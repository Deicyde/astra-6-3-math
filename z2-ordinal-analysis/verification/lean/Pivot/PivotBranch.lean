import PivotLeaf

/-! Realize left atoms by certificates, and interpret each right atom
as an operation which closes a branch upon receipt of its certificate.
A compound occurrence has to be literally present. -/
namespace FiniteCopy.Branch
open Formula

def Reject (R : Arithmetic) (k : ScopeLimit) (Γ : Sequent) (A : Source) :=
  ∀ (Δ : Sequent) (s : Ren), Slice Γ Δ s → Fact R Δ (A.sub s) → CutFree R k Δ

def Entry (R : Arithmetic) (k : ScopeLimit) (Γ : Sequent) (u : Signed) : Type :=
  if u.formula.rank = 0 then
    match u.side with
      | .left => Fact R Γ u.formula
      | .right => Reject R k Γ u.formula
  else PLift (u ∈ Γ)

def Env (R : Arithmetic) (k : ScopeLimit) (Γ Ξ : Sequent) (s : Ren) :=
  ∀ a ∈ Ξ, Entry R k Γ (a.act s)

def Solves (R : Arithmetic) (k : ScopeLimit) (Ξ : Sequent) :=
  ∀ Γ s, Env R k Γ Ξ s → CutFree R k Γ

variable {R : Arithmetic} {k : ScopeLimit} {Γ Δ Θ Ξ : Sequent} {s t : Ren}
  {A B : Source} {x y : Term} {u v : Signed}

def Reject.apply (r : Reject R k Γ A) (p : Fact R Γ A) : CutFree R k Γ :=
  r Γ unity (Slice.refl _) (by rw [Formula.unity]; exact p)

def Reject.move (r : Reject R k Γ A) (p : Slice Γ Δ s) : Reject R k Δ (A.sub s) :=
  fun _ _ w f => r _ _ (p.trans w) (by rw [sub_sub] at f; exact f)

def Entry.take (m : u ∈ Γ) : Entry R k Γ u := by
  rw [Entry]
  split
  · next z =>
      rcases u with ⟨_|_,A⟩
      · exact Fact.use z m
      exact fun Δ s w f => CutFree.done (w _ m) f
  exact ⟨m⟩

def Entry.positive (z : A.rank = 0) (p : Fact R Γ A) : Entry R k Γ (lhs A) := by
  simp only [Entry, lhs, z, if_true]
  exact p

def Entry.negative (z : A.rank = 0) (r : Reject R k Γ A) : Entry R k Γ (rhs A) := by
  simp only [Entry, rhs, z, if_true]
  exact r

def Entry.fact (e : Entry R k Γ (lhs A)) (z : A.rank = 0) : Fact R Γ A := by
  simp only [Entry, lhs, z, if_true] at e
  exact e

def Entry.reject (e : Entry R k Γ (rhs A)) (z : A.rank = 0) : Reject R k Γ A := by
  simp only [Entry, rhs, z, if_true] at e
  exact e

theorem Entry.present (e : Entry R k Γ u) (n : u.formula.rank ≠ 0) : u ∈ Γ := by
  rw [Entry,if_neg n] at e
  exact e.down

def Entry.move (e : Entry R k Γ u) (w : Slice Γ Δ s) : Entry R k Δ (u.act s) := by
  by_cases z : u.formula.rank = 0
  · rcases u with ⟨_|_,A⟩
    · exact .positive (A := A.sub s) (by rw [rank_sub]; exact z)
        ((Entry.fact (A := A) e z).move w)
    exact .negative (A := A.sub s) (by rw [rank_sub]; exact z)
        ((Entry.reject (A := A) e z).move w)
  exact .take (w _ (e.present z))

def Env.move (v : Env R k Γ Ξ s) (p : Slice Γ Δ t) : Env R k Δ Ξ (s.comp t) :=
  fun a h => by
    rw [←Signed.act_twice]
    exact (v a h).move p

def Env.add (v : Env R k Γ Ξ s) (a : Signed) : Env R k (a::Γ) Ξ s := by
  have e := v.move ((Slice.refl Γ).add a)
  rw [Sub.identity_right] at e
  exact e

def Env.lift (v : Env R k Γ Ξ s) : Env R k Γ.lift Ξ.lift s.lift := by
  intro a h
  have l := Signed.original h
  rw [←l.2,Signed.act_raise]
  exact (v _ l.1).move (Slice.under _)

def Env.head (v : Env R k Γ (u::Ξ) s) : Entry R k Γ (u.act s) :=
  v u List.mem_cons_self

def Env.tail (v : Env R k Γ (u::Ξ) s) : Env R k Γ Ξ s :=
  fun _ h => v _ (List.mem_cons_of_mem _ h)

def Env.cons (v : Env R k Γ Ξ s) (p : Entry R k Γ (u.act s)) : Env R k Γ (u::Ξ) s :=
  fun a h => if e : a = u then e.symm ▸ p else v a ((List.mem_cons.mp h).resolve_left e)

def Env.pick (v : Env R k Γ Ξ s) (is : List Nat) : Env R k Γ (Ξ.pick is) s := by
  intro a h
  by_cases e : a ∈ Ξ
  · exact v a e
  have eq := (Sequent.origin h).resolve_left e
  rw [eq]
  exact Entry.positive (A := truth.sub s) rfl (.refl _)

def Env.self (R : Arithmetic) (k : ScopeLimit) (Γ : Sequent) : Env R k Γ Γ unity :=
  fun a m => by rw [Signed.act_id]; exact .take m

def Env.slot (v : Env R k Γ Ξ s) (m : u.act s ∈ Γ) : Env R k Γ (u::Ξ) s :=
  v.cons (.take m)

def Env.putL (v : Env R k Γ Ξ s) (z : A.rank = 0) (p : Fact R Γ (A.sub s)) :
    Env R k Γ (lhs A :: Ξ) s :=
  v.cons (.positive (A := A.sub s) (by rwa [rank_sub]) p)

def Env.putR (v : Env R k Γ Ξ s) (z : A.rank = 0) (p : Reject R k Γ (A.sub s)) :
    Env R k Γ (rhs A :: Ξ) s :=
  v.cons (.negative (A := A.sub s) (by rwa [rank_sub]) p)

def Env.yes (v : Env R k Γ (lhs A::Ξ) s) (z : A.rank = 0) : Fact R Γ (A.sub s) :=
  Entry.fact (A := A.sub s) v.head (by rwa [rank_sub])

def Env.no (v : Env R k Γ (rhs A::Ξ) s) (z : A.rank = 0) : Reject R k Γ (A.sub s) :=
  Entry.reject (A := A.sub s) v.head (by rwa [rank_sub])

end FiniteCopy.Branch
