import PivotPadding

/-! The numbers that can affect a future allocation are captured numbers,
explicit arguments, numerical inputs and the finitely many terms of the
program. Addresses and word codes do not themselves serve as loop counters. -/
namespace FiniteCopy

def Language.Major (L : Language) (l c : Nat) :=
  ∀ {b r x y}, c ≤ b → r ≤ b → x ≤ b → y ≤ b → L.eval r x y ≤ rate l b

def Env.Small (E : Env) (b : Nat) := ∀ p ∈ E, p.num ≤ b

def Term.cost : Term → Nat
  | .var _ => 0
  | .lit n => n
  | .app r x y => max r (max x.cost y.cost)+1

def Code.cost : Code → Nat
  | .call p => p.number.cost
  | .unpack _ | .impossible => 0
  | .select _ c | .declare _ c | .pack _ c | .cast _ c | .refl _ c
  | .eqAx _ _ c | .pred c => c.cost
  | .make _ _ _ a b => max a.cost b.cost
  | .induct _ _ t u v w => max t.cost (max u.cost (max v.cost w.cost))

def Body.Small (b : Nat) : Body → Prop
  | .bind _ _ _ E _ c | .unary _ _ E _ c => E.Small b ∧ c.cost ≤ b
  | .root | .oracle => True

def Cell.Small (b : Nat) : Cell → Prop
  | .closure d => d.Small b
  | _ => True

def Control.Small (b : Nat) : Control → Prop
  | .boot c => c.cost ≤ b
  | .run E _ c => E.Small b ∧ c.cost ≤ b
  | .send _ p _ _ => p.num ≤ b
  | .ask i _ => i ≤ b
  | .drive _ => True

def History.Small (u : History) (b : Nat) := ∀ p ∈ u.sent, p.2 ≤ b

structure Board.Small (b : Nat) (M : Board) : Prop where
  cells : ∀ i, (M.cells i).Small b
  hist : M.hist.Small b

variable {T : Task} {L : Language} {M : Board} {E : Env} {p : Param} {t : Term}
  {z : Control} {u : History} {d : Body} {b x y i j k l c : Nat} {D : Cell}

theorem Env.Small.lookup (e : E.Small b) (i : Nat) : (E.lookup i).num ≤ b := by
  rw [Env.lookup]
  cases h : E[i]? with
  | none => exact Nat.zero_le _
  | some a => exact e a (List.mem_iff_getElem?.mpr ⟨_,h⟩)

theorem Env.Small.mono (e : E.Small b) (l : b ≤ x) : E.Small x :=
  fun _ h => Nat.le_trans (e _ h) l

theorem Env.Small.add (e : E.Small b) (l : p.num ≤ b) : Env.Small (p::E) b := by
  intro q h
  rcases List.mem_cons.mp h with rfl|h
  · exact l
  exact e _ h

theorem Env.Small.move (e : E.Small b) (f : Nat → Nat) : (E.move f).Small b := by
  intro q h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact e p hp

theorem Term.estimate (m : L.Major l c) (cb : c ≤ b) (small : t.cost ≤ b) (env : E.Small b) :
    t.ground L E ≤ iterate (rate l) b t.cost := by
  induction t with
  | lit =>
    exact Nat.le_trans small (Nat.le_trans (Nat.le_add_right _ _) (iterate_rate_ge _ _ _))
  | var i => exact env.lookup i
  | app r x y ih jh =>
    rw [cost] at small ⊢
    rw [iterate_succ]
    let a := max r (max x.cost y.cost)
    have high : b ≤ iterate (rate l) b a :=
      Nat.le_trans (Nat.le_add_right _ _) (iterate_rate_ge _ _ _)
    exact m (Nat.le_trans cb high) (Nat.le_trans (by omega : r ≤ b) high)
      (Nat.le_trans (ih (by omega)) (iterate_steps (rate_above _) (by omega) _))
      (Nat.le_trans (jh (by omega)) (iterate_steps (rate_above _) (by omega) _))

theorem Term.small (m : L.Major l c) (cb : c ≤ b) (sz : t.cost ≤ b) (env : E.Small b) :
    t.ground L E ≤ rate (l+1) b :=
  Nat.le_trans (t.estimate m cb sz env) (rate_iter (Nat.le_succ _) (Nat.le_succ_of_le sz))

theorem History.Small.push (s : u.Small b) (L : Language) (l : i ≤ b) :
    (u.push L i).Small b := by
  intro p h
  rcases List.mem_cons.mp h with rfl|h
  · exact l
  exact s _ h

theorem History.Small.reply (s : u.Small b) (i : Nat) : u.reply i ≤ b := by
  unfold History.reply
  unfold History.Small at s
  generalize u.sent = ps at s ⊢
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    rw [History.answer]
    split
    · exact s p List.mem_cons_self
    exact ih (fun _ l => s _ (List.mem_cons_of_mem _ l))

theorem Body.Small.mono (s : d.Small b) (l : b ≤ x) : d.Small x := by
  cases d with
  | root | oracle => trivial
  | bind | unary =>
    rw [Small] at s
    exact ⟨s.1.mono l,Nat.le_trans s.2 l⟩

theorem Body.Small.move (s : d.Small b) (f : Nat → Nat) : (d.move f).Small b := by
  cases d with
  | root | oracle => trivial
  | bind | unary =>
    rw [Small] at s
    exact ⟨s.1.move _,s.2⟩

theorem Body.Small.enter (s : d.Small b) (l : p.num ≤ b) (x y : Nat) :
    (d.enter p x y).Small b := by
  cases d with
  | root => trivial
  | oracle => exact l
  | bind =>
    rw [Small] at s
    exact ⟨s.1.add l,s.2⟩
  | unary => exact s

theorem Cell.Small.mono (s : D.Small b) (l : b ≤ x) : D.Small x := by
  cases D with
  | closure d => exact Body.Small.mono (d := d) s l
  | _ => trivial

theorem Cell.Small.move (s : D.Small b) (f : Nat → Nat) : (D.move f).Small b := by
  cases D with
  | closure d => exact Body.Small.move (d := d) s _
  | _ => trivial

theorem Control.Small.mono (s : z.Small b) (l : b ≤ x) : z.Small x := by
  cases z with
  | drive => trivial
  | run =>
    rw [Small] at s
    exact ⟨s.1.mono l,Nat.le_trans s.2 l⟩
  | _ => exact Nat.le_trans s l

end FiniteCopy
