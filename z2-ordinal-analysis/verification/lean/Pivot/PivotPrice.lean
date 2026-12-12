import PivotControlSize

/-! Local magnitude bounds on requests and transitions. These are
bounds for all raw commands, even outside a legal computation. -/
namespace FiniteCopy

structure Effect.Small (b : Nat) (a : Effect) : Prop where
  digit : a.request.digit ≤ b
  cells : ∀ i, (a.write i).Small b
  control : a.control.Small b

structure State.Small (b : Nat) (s : State) : Prop where
  board : s.board.Small b
  control : s.control.Small b

variable {T : Task} {M : Board} {E : Env} {p : Param} {xs : Refs}
  {z : Control} {u : History} {d : Body} {b x y i j k l c n f : Nat} {D : Cell}
  {a : Effect} {B : Batch} {w : Nat → Cell} {r : Code} {s : State}

theorem Board.Small.mono (m : M.Small x) (l : x ≤ y) : M.Small y :=
  ⟨fun i => (m.cells i).mono l,fun _ h => Nat.le_trans (m.hist _ h) l⟩

theorem Board.Small.receive (m : M.Small x) (L : Language) (l : i ≤ x) :
    (M.receive L i).Small x := ⟨m.cells,m.hist.push _ l⟩

theorem Board.Small.fetch (m : M.Small b) (f : Nat) : (M.fetch f).Small b := by
  have e := m.cells f
  rw [Board.fetch]
  cases h : M.cells f <;> rw [h] at e <;> exact e

theorem Board.Small.invoke (m : M.Small b) (pos : 0 < b) (val : p.num ≤ b) :
    (Effect.invoke T M f p x y).Small b :=
  ⟨pos,m.cells,(m.fetch f).enter val _ _⟩

theorem Board.Small.expose (m : M.Small b) (pos : 0 < b) :
    (Effect.expose M i j f).Small b := by
  refine ⟨pos,?_,Nat.zero_le _⟩
  intro x
  change (M.replica i x).Small b
  rw [Board.replica]
  split
  · exact m.cells _
  exact (m.cells _).move _

theorem Board.Small.allocate (m : M.Small b) (dig : n+1 ≤ b)
    (v : ∀ i, (w i).Small b) (q : z.Small b) :
    (Effect.allocate T M n w z).Small b := by
  refine ⟨dig,?_,q⟩
  intro x
  change (M.fill T.colors n w x).Small b
  rw [Board.fill]
  split
  · exact m.cells _
  dsimp only
  split
  · exact v _
  trivial

theorem Board.Small.one (m : M.Small b) (dig : 2 ≤ b) (v : D.Small b) (q : z.Small b) :
    (Effect.one T M D z).Small b :=
  m.allocate dig (fun _ => v) q

theorem Board.Small.resume (m : M.Small b) (pos : 0 < b) (e : E.Small b) (l : r.cost ≤ b) :
    (Effect.resume T M E xs r).Small b :=
  m.allocate pos (fun _ => by trivial) ⟨e,l⟩

theorem Board.Small.batch (m : M.Small b) (e : B.env.Small b)
    (cnt : B.count T + 2 ≤ b) (base : B.base.cost ≤ b)
    (step : B.step.cost ≤ b) (goal : B.goal.cost ≤ b) :
    (B.effect T M).Small b := by
  refine m.allocate cnt ?_ ⟨e,base⟩
  rintro (_|i)
  · exact ⟨e,goal⟩
  exact ⟨e.add (p := .atNum (B.count T - (i+1))) (by
    change B.count T - (i+1) ≤ b; omega),step⟩

/-- At this cost a single source operation, and any number of nested
arithmetic symbols already present in its terms, fit the new budget. -/
def costLevel (l : Nat) := l+1+2

theorem cost_big (l : Nat) (pos : 0 < x) :
    rate (l+1) x + 2 ≤ rate (costLevel l) x := rate_two pos _

theorem Code.priced (maj : T.lang.Major l c) (cx : c ≤ x) (pos : 0 < x)
    (m : M.Small x) (e : E.Small x) (q : r.cost ≤ x) :
    (r.execute T M E xs).Small (rate (costLevel l) x) := by
  have large := cost_big l pos
  have xl := rate_above (l+1) x
  have xb := rate_above (costLevel l) x
  have b := m.mono xb
  have env := e.mono xb
  cases r with
  | call p =>
    exact b.invoke (by omega) (p := p.ground T.lang E)
      (Nat.le_trans (Term.small (t := p.number) maj cx q e) (by omega))
  | unpack t => exact b.expose (by omega)
  | select | pred | cast | eqAx | refl => exact b.resume (by omega) env (Nat.le_trans q xb)
  | impossible =>
    exact b.allocate (n := 0) (by omega) (fun _ => by trivial)
      (show (Control.run E xs .impossible).Small _ from ⟨env,Nat.zero_le _⟩)
  | declare D a =>
    exact b.one (by omega) (by trivial)
      ⟨env.add (p := Effect.markParam M.last) (Nat.zero_le _),Nat.le_trans q xb⟩
  | pack t a => exact b.one (by omega) (by trivial) ⟨env,Nat.le_trans q xb⟩
  | make Γ A B u v =>
    rw [cost] at q
    exact b.one (by omega) ⟨env,by change u.cost ≤ _; omega⟩ ⟨env,by change v.cost ≤ _;omega⟩
  | induct Γ Y t u v w =>
    rw [cost] at q
    have tg := t.small maj cx (by omega) e
    exact b.batch (B := .mk Γ Y t u v w E xs) env
      (by change t.ground T.lang E + 2 ≤ _; omega) (by change u.cost ≤ _;omega)
      (by change v.cost ≤ _;omega) (by change w.cost ≤ _;omega)

theorem Control.Small.prepare (q : z.Small b) (s : u.Small b) : (z.prepare u).Small b := by
  cases z with
  | ask n f => exact s.reply n
  | _ => exact q

theorem Control.priced (maj : T.lang.Major l c) (cx : c ≤ x) (pos : 0 < x)
    (m : M.Small x) (q : z.Small x) :
    (z.execute T M).Small (rate (costLevel l) x) := by
  have large := cost_big l pos
  have xb := rate_above (costLevel l) x
  have b := m.mono xb
  cases z with
  | run E xs r =>
    rw [Small] at q
    exact Code.priced maj cx pos m q.1 q.2
  | boot r =>
    exact b.one (by omega) (by trivial) ⟨fun _ h => (List.not_mem_nil h).elim,Nat.le_trans q xb⟩
  | drive w => exact b.one (by omega) (by trivial) (Nat.zero_le _)
  | ask n f => exact b.invoke (by omega) (b.hist.reply n)
  | send f p x y => exact b.invoke (by omega) (Nat.le_trans q xb)

theorem State.Small.priced (q : s.Small x) (maj : T.lang.Major l c)
    (cx : c ≤ x) (pos : 0 < x) (le : i ≤ x) :
    (s.action T i).request.digit ≤ rate (costLevel l) x ∧
      (s.next T i).Small (rate (costLevel l) x) := by
  have entered := q.board.receive T.lang le
  have r := Control.priced maj cx pos entered (q.control.prepare entered.hist)
  exact ⟨r.digit,⟨r.cells,(entered.mono (rate_above (costLevel l) _)).hist⟩,r.control⟩

end FiniteCopy
