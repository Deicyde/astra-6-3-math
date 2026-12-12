import PivotExtend

/-! Extraction for a binary numerical function of *the original*
signature. The input proof is allowed arbitrary logical cuts. -/
namespace FiniteCopy
open Formula

def asksZero (a : Nat) : Source :=
  neg (neg (.eqn (.app (a+5) (.var 1) (.var 0)) (.lit 0)) truth) truth

def Binary (b : Nat → Nat → Nat) := ∀ n t, b n t = 0 ∨ b n t = 1

theorem Expand.ask (a : Nat) : form a (asksZero a) = Search.total := by
  have e : index a (a+5) = 6 := by rw [index,if_neg (by omega),if_pos rfl]
  simp only [asksZero,form,term,e]
  rfl

variable {R : Arithmetic} {a h : Nat} {p : Proof} {b : Nat → Nat → Nat} {g : Nat → Nat}

theorem Proof.extended (ok : p.accepts R [rhs (asksZero a)] = true) :
    (Expand.tree a p).accepts (Expand.system R a) [rhs Search.total] = true := by
  have q := Expand.accepts a ok
  rw [Expand.seq_cons,Expand.sign_right,Expand.ask] at q
  exact q

theorem Proof.search_bound (v : R.lang.Primitive) (s : Binary (R.lang.aux a))
    (ok : p.accepts R [rhs (asksZero a)] = true) :
    ∃ h, h ≤ p.compHeight ∧ ∃ c, ∀ n,
      FirstOf (R.lang.aux a) n (bounded (R.lang.aux a) n (duration h (n+c))) := by
  obtain ⟨pr,_,l⟩ := compress_total (extended ok)
  rw [compHeight,Expand.demand] at l
  obtain ⟨c,cc⟩ := one_call (Expand.equations R a) s (Expand.primitive v a) pr
  exact ⟨_,l,c,fun n => (cc n).firstOf⟩

theorem Proof.principal_function (v : R.lang.Primitive) (s : Binary (R.lang.aux a))
    (ok : p.accepts R [rhs (asksZero a)] = true)
    (post : PR2 Nat.succ b) (r : ∀ n i, FirstOf (R.lang.aux a) n i → g n = b n i) :
    PR (duration p.compHeight) g := by
  have q := comp_extract (Expand.equations R a) s (Expand.primitive v a)
    (extended ok) post (fun n i l => r n i l.firstOf)
  rw [compHeight,Expand.demand] at q
  exact q

theorem Proof.lower_depth (v : R.lang.Primitive) (s : Binary (R.lang.aux a))
    (ok : p.accepts R [rhs (asksZero a)] = true)
    (spec : ∀ n i, R.lang.aux a n i = 0 → EmptyAt h n i) (high : 7 ≤ h) :
    ∃ D ∈ p.instances, h ≤ D.rank+4 := by
  have q := comp_barrier (Expand.equations R a) s (Expand.primitive v a) (extended ok) spec
  rw [compHeight,Expand.demand] at q
  exact comp_occurrence high q

end FiniteCopy
