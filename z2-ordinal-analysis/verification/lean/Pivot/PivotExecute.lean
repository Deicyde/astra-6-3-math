import PivotChain

/-! A total function on raw command trees. On malformed inputs its result
is immaterial. The theorem rules out all such cases from the syntax alone. -/
namespace FiniteCopy

namespace Code

open Effect Formula

def execute (T : Task) (M : Board) (E : Env) (xs : Refs) : Code → Effect
  | .call p => invoke T M (xs[0]?.getD 0) (p.ground T.lang E) (xs[1]?.getD 0) (xs[2]?.getD 0)
  | .select is c => resume T M E (indexList xs 0 is) c
  | .make Γ A B b c => Effect.make T M E xs Γ A B b c
  | .declare D c => Effect.declare T M E xs D c
  | .pack t c => Effect.pack T M E xs t c
  | .unpack _ => expose M (xs[0]?.getD 0) (xs[1]?.getD 0) (xs[2]?.getD 0)
  | .induct Γ X t b s g => (Batch.mk Γ X t b s g E xs).effect T M
  | .refl _ c | .eqAx _ _ c => resume T M E (0::xs) c
  | .pred c => resume T M E xs c
  | .cast _ c => resume T M E xs.tail c
  | .impossible => allocate T M 0 (fun _ => .blank) (.run E xs .impossible)

variable {T : Task} {M : Board} {E : Env} {xs : Refs} {Γ : Ctx}
    {c : Code} {A B : Source} {t : Term} {X : SetExp Unit}

theorem call_valid (ok : M.Checked T) (early : E.Before M.last) (p : PairArg Unit)
    (v : Values T M M.last E
      (.plain (.neg A B) :: .plain (A.inst p) :: .plain (B.inst p) :: Γ) xs) :
    (execute T M E xs (.call p)).Valid T M := by
  obtain ⟨f,vs,rfl,callee,v1⟩ := v.split
  obtain ⟨x,ws,rfl,left,v2⟩ := v1.split
  obtain ⟨y,_,rfl,right,_⟩ := v2.split
  rw [Slot.gr, gr_neg] at callee
  rw [Slot.gr, inst_gr, ← family_at] at left right
  exact invoke_valid ok (p := p.ground T.lang E) (p.set.before early) callee left right

theorem unpack_valid (ok : M.Checked T)
    (v : Values T M M.last E
      (.marker X A :: .plain (.mem t X) :: .plain (kont (A.inst (.numberOnly t))) :: Γ) xs) :
    (execute T M E xs (.unpack t)).Valid T M := by
  obtain ⟨m,vs,rfl,key,v1⟩ := v.split
  obtain ⟨n,ws,rfl,receipt,v2⟩ := v1.split
  obtain ⟨f,_,rfl,caller,_⟩ := v2.split
  rw [Slot.gr] at key
  rw [Slot.gr, gr_mem] at receipt
  rw [Slot.gr, gr_kont, inst_number] at caller
  exact expose_valid ok key receipt caller

theorem execute_valid (ok : M.Checked T) (room : M.graph.Room T.colors M.last c.grade)
    (early : E.Before M.last) (v : Values T M M.last E Γ xs)
    (pr : Proves T.arith Γ c) (sz : c.maxRow < T.colors) :
    (c.execute T M E xs).Valid T M := by
  cases pr with
  | call p => exact call_valid ok early p v
  | select is q => exact resume_valid ok room early (v.select is) q sz
  | make b q => exact make_valid ok room early v b q sz
  | declare q => exact declare_valid ok room early v q sz
  | pack q => exact pack_valid ok room early v q sz
  | unpack t => exact unpack_valid ok v
  | @induct Γ X t b s g bp sp gp =>
    rw [maxRow] at sz
    let B := Batch.mk Γ X t b s g E xs
    have h : B.Checks T M :=
      ⟨ok,room,early,v,bp,sp,gp,by change b.maxRow < _; omega,
        by change s.maxRow < _; omega,by change g.maxRow < _; omega⟩
    exact h.valid
  | @refl Γ t c q =>
    refine resume_valid ok room early (.cons ?_ v) q sz
    rw [Slot.gr, gr_eqn]
    exact .eqn _ (Nat.zero_le _)
  | @eqAx Γ i args c q =>
    refine resume_valid ok room early (.cons ?_ v) q sz
    rw [Slot.gr, gr_eqn]
    change Available _ _ _ (.plain (.eqn
      (.lit ((T.arith.instancePair i args).1.ground T.arith.lang E))
      (.lit ((T.arith.instancePair i args).2.ground T.arith.lang E)))) _
    rw [Arithmetic.instance_holds]
    exact .eqn _ (Nat.zero_le _)
  | @pred Γ t u c q =>
    obtain ⟨x,_,rfl,eq,rest⟩ := v.split
    rw [Slot.gr, gr_eqn, Term.ground_succ, Term.ground_succ] at eq
    refine resume_valid ok room early (.cons ?_ rest) q sz
    rw [Slot.gr, gr_eqn, Nat.succ.inj eq.eqn_true]
    exact .eqn _ eq.le
  | @cast Γ t u A c q =>
    obtain ⟨_,_,rfl,eq,v'⟩ := v.split
    obtain ⟨_,_,rfl,val,rest⟩ := v'.split
    rw [Slot.gr, gr_eqn] at eq
    rw [Slot.gr, inst_number, eq.eqn_true] at val
    refine resume_valid ok room early (.cons ?_ rest) q sz
    rw [Slot.gr, inst_number]
    exact val
  | impossible t =>
    obtain ⟨_,_,_,eq,_⟩ := v.split
    rw [Slot.gr, gr_eqn, Term.ground_succ] at eq
    exact (Nat.succ_ne_zero _ eq.eqn_true).elim

end Code

def Control.execute (T : Task) (M : Board) : Control → Effect
  | .boot c => Effect.boot T M c
  | .run E xs c => c.execute T M E xs
  | .drive w => Effect.drive T M w
  | .send f p x y => Effect.invoke T M f p x y
  | .ask n f => Effect.invoke T M f (.atNum (M.hist.reply n)) 0 0

theorem Ready.execute_valid {T : Task} {M : Board} {c : Control}
    (rd : Ready T M c) (now : c.Now) (ok : M.Checked T)
    (room : M.graph.Room T.colors M.last c.grade) :
    (c.execute T M).Valid T M := by
  cases rd with
  | boot p s => exact Effect.boot_valid ok room p s
  | run early v p s => exact Code.execute_valid ok room early v p s
  | drive val => exact Effect.drive_valid ok room val
  | send early callee l r => exact Effect.invoke_valid ok early callee l r
  | ask => exact False.elim now

end FiniteCopy
