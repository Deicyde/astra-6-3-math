import PivotAllocate

/-! The constructors of new functions, set names and membership witnesses. -/
namespace FiniteCopy.Effect
open Formula Challenge

def boot (T : Task) (M : Board) (c : Code) : Effect :=
  one T M (.closure .root) (.run [] [M.last] c)

def drive (T : Task) (M : Board) (w : Nat) : Effect :=
  one T M (.closure .oracle) (.send w (.atNum 0) 0 M.last)

def make (T : Task) (M : Board) (E : Env) (xs : Refs)
    (Γ : Ctx) (A B : Source) (b c : Code) : Effect :=
  one T M (.closure (.bind Γ A B E xs b)) (.run E (M.last::xs) c)

def markParam (m : Nat) : Param := ⟨0, .decl m⟩

def declare (T : Task) (M : Board) (E : Env) (xs : Refs) (D : Source) (c : Code) : Effect :=
  one T M (.mark D E) (.run (markParam M.last :: E) (M.last::xs) c)

def pack (T : Task) (M : Board) (E : Env) (xs : Refs) (t : Term) (c : Code) : Effect :=
  one T M (.token (xs[0]?.getD 0) (t.ground T.lang E) (xs[1]?.getD 0))
    (.run E (M.last::xs) c)

variable {T : Task} {M : Board} {E : Env} {xs : Refs} {Γ : Ctx} {A B D : Source}
    {t : Term} {X : SetExp Unit} {b c : Code} {w : Nat}

theorem boot_valid (ok : M.Checked T)
    (room : M.graph.Room T.colors M.last (max 1 c.grade+1))
    (pr : Proves T.arith (context T.testId) c) (sz : c.maxRow < T.colors) :
    (boot T M c).Valid T M := by
  refine one_valid ok room (Nat.le_max_right _ _) ?_
  intro N s
  have cap : (Body.root.type T).rank + 1 < T.colors := T.space
  refine ⟨⟨trivial,cap,s.space.reduce (Nat.le_max_left _ _)⟩,
    .run (fun _ mem => False.elim (List.not_mem_nil mem)) (.cons ?_ .nil) pr sz⟩
  rw [Slot.gr, gr_kont, word_gr]
  exact s.closure cap

theorem drive_valid (ok : M.Checked T) (room : M.graph.Room T.colors M.last 1)
    (value : Available T M M.last (.plain (word T.testId)) w) :
    (drive T M w).Valid T M := by
  refine one_valid (d := 0) ok room (Nat.le_refl _) ?_
  intro N s
  have cap : (Body.oracle.type T).rank+1 < T.colors := Nat.lt_trans (by decide : 3 < 5) T.space
  exact ⟨⟨trivial,cap,s.space⟩,
    .send (A := .mem (.lit 0) (.var 0)) (B := hBody T.testId) (by trivial)
      (value.keep s.next) (.external (Nat.zero_le _) (s.next.hist ok.history.root)) (s.closure cap)⟩

theorem make_valid (ok : M.Checked T) (room : M.graph.Room T.colors M.last
    (max b.grade c.grade+1)) (early : E.Before M.last) (v : Values T M M.last E Γ xs)
    (p : Proves T.arith (sources A B Γ) b) (q : Proves T.arith (.plain (.neg A B) :: Γ) c)
    (sz : (Code.make Γ A B b c).maxRow < T.colors) :
    (make T M E xs Γ A B b c).Valid T M := by
  rw [Code.maxRow] at sz
  refine one_valid ok room (Nat.le_max_right _ _) ?_
  intro N s
  have low : ((Body.bind Γ A B E xs b).type T).rank+1 < T.colors := by
    rw [Body.type, gr_rank]; omega
  exact ⟨⟨⟨early,v.keep s.old,p,by omega⟩, low, s.space.reduce (Nat.le_max_left _ _)⟩,
    .run (early.later s.next.endpoint)
      (.cons (s := .plain (.neg A B)) (s.closure low) (v.keep s.next)) q (by omega)⟩

theorem declare_valid (ok : M.Checked T) (room : M.graph.Room T.colors M.last (c.grade+1))
    (early : E.Before M.last) (v : Values T M M.last E Γ xs)
    (p : Proves T.arith (newMarker D :: raiseCtx Γ) c)
    (sz : (Code.declare D c).maxRow < T.colors) :
    (declare T M E xs D c).Valid T M := by
  rw [Code.maxRow] at sz
  refine one_valid ok room (Nat.le_refl _) ?_
  intro N s
  have cap : D.rank+3 < T.colors := by omega
  refine ⟨⟨early, cap⟩, .run ((early.later s.next.endpoint).push s.lt)
    (.cons ?_ ((v.keep s.next).raise _)) p (by omega)⟩
  rw [newMarker_gr]
  exact .marker s.hit cap (s.edge cap)

theorem pack_valid (ok : M.Checked T) (room : M.graph.Room T.colors M.last (c.grade+1))
    (early : E.Before M.last)
    (v : Values T M M.last E (.marker X D :: .plain (D.inst (.numberOnly t)) :: Γ) xs)
    (p : Proves T.arith (.plain (.mem t X) :: .marker X D ::
      .plain (D.inst (.numberOnly t)) :: Γ) c)
    (sz : (Code.pack t c).maxRow < T.colors) :
    (pack T M E xs t c).Valid T M := by
  rw [Code.maxRow] at sz
  obtain ⟨m,vs,rfl,key,vsok⟩ := v.split
  obtain ⟨x,zs,rfl,val,_⟩ := vsok.split
  rw [Slot.gr] at key
  rw [Slot.gr, inst_number] at val
  refine one_valid ok room (Nat.le_refl _) ?_
  intro N s
  have k := key.keep s.old
  have payload := val.keep s.old
  obtain ⟨F,E',eq,ty,hit,cap,edge⟩ := k.get_marker
  rw [ty] at payload
  refine ⟨⟨F,E',hit,cap,edge,payload⟩, .run (early.later s.next.endpoint)
    (.cons ?_ (v.keep s.next)) p (by omega)⟩
  rw [Slot.gr, gr_mem, eq]
  exact .token s.hit (s.edge (by omega))

end FiniteCopy.Effect
