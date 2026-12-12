import FrameFinite

namespace Frame
open Sites

theorem Recorded.order {L : Type} [Sites L] {O : Observations L h}
    {e u P} (r : Recorded O u e P) : Orderly u := by
  cases r with
  | last o | head o => exact (show _ ∧ _ from o.2).2

namespace Profile
open FiniteCopy.Ranks
noncomputable section
open Classical

scoped instance source : Sites Level where
  rel := Before
  wf := before_wf
  trans := Before.trans
  permit := fun _ _ _ => False

def prefixCode (t : Tree) : World Level → Nat
  | [] => 0
  | x::u => pair (pin t x) (prefixCode t u) + 1

theorem prefix_eq {t : Tree} {u v : World Level} (a : Orderly u)
    (b : Above (.tree t) u) (k : prefixCode t u = prefixCode t v) : v = u := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [prefixCode]
  | cons x u ih =>
    cases v with
    | nil => simp [prefixCode] at k
    | cons y v =>
      rw [prefixCode,prefixCode] at k
      obtain ⟨p,r⟩ := pair_eq (Nat.succ.inj k)
      have h : x ◁ .tree t := b
      rw [Orderly] at a
      rw [pin_eq p h,ih a.2 (a.1.trans h) r]

structure Question (h : Nat) where
  s : Nat
  u : World Level
  P : Spine (Piece h)
  J : Masks

def Question.code (t : Tree) (q : Question h) :=
  pair q.s (pair (prefixCode t q.u) (pair (Finite.chain q.P) (vec q.J q.P.count)))

def Answer (O : Observations Level h) (q : Question h) (e : List Level) :=
  Recorded O q.u e q.P ∧ Above .top (reach q.u e) ∧ Uses h q.s (rows O) q.J e .top

variable {h : Nat} {O : Observations Level h} {q r : Question h} {t : Tree} {e : List Level}

theorem Answer.transfer (k : q.code t = r.code t) (a : Orderly q.u)
    (b : Above (.tree t) q.u) (y : Answer O r e) : Answer O q e := by
  obtain ⟨s,g⟩ := pair_eq k
  obtain ⟨p,w⟩ := pair_eq g
  obtain ⟨c,l⟩ := pair_eq w
  have u := prefix_eq a b p
  have m := Finite.chain_eq c
  obtain ⟨z,v,x⟩ := y
  rw [←m] at l
  rw [←m,u] at z
  rw [u] at v
  refine ⟨z,v,?_⟩
  intro i M atI j h1 jh js enabled
  have ij := (AtPos.get ([] : List Level) atI).lt
  rw [reach_length,List.length_nil,Nat.zero_add,Nat.zero_add,z.length] at ij
  rw [vec_eq l _ ij] at enabled
  exact x i M atI j h1 jh (s ▸ js) enabled

def highTree : World Level → Tree
  | .tree t::_ => t
  | _ => .tip

def chosen (O : Observations Level h) (t : Tree) (k : Nat) : Tree :=
  if y : ∃ w, ∃ q : Question h, ∃ e, q.code t = k ∧ Answer O q e ∧ w = reach q.u e then
    highTree y.choose else .tip

def grow (O : Observations Level h) (t : Tree) :=
  Tree.node fun i => if i = 0 then t else chosen O t (i-1)

theorem previous (O : Observations Level h) (t : Tree) :
    Level.tree t ◁ .tree (grow O t) := by
  change t.Below _
  exact ⟨0,.inl rfl⟩

theorem chosen_lt (O : Observations Level h) (t : Tree) (k : Nat) :
    Level.tree (chosen O t k) ◁ .tree (grow O t) := by
  change (chosen O t k).Below _
  refine ⟨k+1,.inl ?_⟩
  simp

theorem growAnswer (a : Above (.tree t) q.u) (x : Answer O q e) :
    ∃ f, Answer O q f ∧ Above (.tree (grow O t)) (reach q.u f) := by
  have w : ∃ v, ∃ r : Question h, ∃ f,
      r.code t = q.code t ∧ Answer O r f ∧ v = reach r.u f :=
    ⟨_,q,e,rfl,x,rfl⟩
  obtain ⟨r,f,k,y,hv⟩ := w.choose_spec
  have z := y.transfer k.symm x.1.order a
  have g := chosen_lt O t (q.code t)
  have u := prefix_eq x.1.order a (pair_eq (pair_eq k.symm).2).1
  rw [chosen,dif_pos w,hv,u] at g
  refine ⟨f,z,?_⟩
  have o := z.2.1
  cases l : reach q.u f with
  | nil => trivial
  | cons M v =>
    rw [l] at o g
    cases M with
    | top => exact False.elim o
    | tree t => exact g

end
end Profile
end Frame
