import FrameTables
import FrameOpen

/-! Locality under a change of the allowed masks. Constructors for
graphs and tests are independent of that change. -/
namespace Frame

def BelowEq (I : Sites L) (A B : L) := A=B ∨ I.rel A B

def Within (I : Sites L) (u : World L) (B : L) :=
  ∀ ⦃M⦄, M ∈ u → BelowEq I M B

structure Local (I J : Sites L) (B : L) : Prop where
  order : I.rel = J.rel
  gate : ∀ ⦃M N j⦄, BelowEq I N B → I.rel M N → (I.permit M N j ↔ J.permit M N j)

variable {L : Type} {A B M N : L} {I J : Sites L}
  {w u v z : World L} {p : Slot} {r s : Route}

theorem BelowEq.trans (m : BelowEq I M A) (n : BelowEq I A B) : BelowEq I M B := by
  rcases m with rfl|m
  · exact n
  rcases n with rfl|n
  · exact .inr m
  exact .inr (I.trans m n)

theorem Within.tail (l : Within I (A::u) B) : Within I u B :=
  fun {_} m => l (List.mem_cons_of_mem _ m)

theorem Within.cons (l : Within I u B) (a : BelowEq I A B) : Within I (A::u) B := by
  intro M x
  rcases List.mem_cons.mp x with rfl|x
  · exact a
  exact l x

theorem Within.head (l : Within I (A::u) B) : BelowEq I A B := l List.mem_cons_self

theorem within_ok (a : BelowEq I A B) (l : @WorldOK L I (A::u)) :
    Within I (A::u) B := by
  induction u generalizing A with
  | nil => exact Within.cons (fun {_} m => (List.not_mem_nil m).elim) a
  | cons M w ih =>
    have k := l.before
    have h : BelowEq I M A := .inr k
    exact (ih (h.trans a) (l.tail (by simp))).cons a

theorem switch_above (r : I.rel = J.rel) (A : L) (w : World L) :
    @Above L I A w = @Above L J A w := by
  cases w with
  | nil => rfl
  | cons B w => exact congrArg (fun f : L → L → Prop => f B A) r

theorem switch_orderly (r : I.rel = J.rel) (w : World L) :
    @Orderly L I w = @Orderly L J w := by
  induction w with
  | nil => rfl
  | cons A w ih =>
    change (@Above L I A w ∧ @Orderly L I w) = (@Above L J A w ∧ @Orderly L J w)
    rw [ih,switch_above r]

theorem switch_ok (r : I.rel = J.rel) (w : World L) :
    @WorldOK L I w = @WorldOK L J w := by unfold WorldOK;rw [switch_orderly r]

theorem Within.change (l : Within I w B) (r : I.rel = J.rel) : Within J w B := by
  intro A m
  unfold BelowEq
  rw [←r]
  exact l m

theorem Local.symm (a : Local I J B) : Local J I B := by
  refine ⟨a.order.symm,?_⟩
  intro M N j n m
  unfold BelowEq at n
  rw [←a.order] at n m
  exact (a.gate n m).symm

theorem Local.narrow (e : Local I J B) (a : BelowEq I A B) : Local I J A :=
  ⟨e.order,fun {_ _ _} h => e.gate (h.trans a)⟩

theorem Within.next (l : Within I u B) (t : @Step L I u p v) : Within I v B := by
  induction t with
  | here q _ _ => exact (l.tail.cons ((BelowEq.trans (.inr q)) l.head)).cons l.head
  | lift t ih => exact (ih l.tail).cons l.head

theorem Within.path (l : Within I u B) (t : @Path L I u r v) : Within I v B := by
  induction t with
  | start => exact l
  | next _ q ih => exact ih.next q

theorem Local.next (e : Local I J B) (l : Within I u B) (t : @Step L I u p v) :
    @Step L J u p v := by
  induction t with
  | here q h k =>
    refine .here ?_ ?_ ((e.gate l.head q).mp k)
    · rw [←e.order];exact q
    rw [←switch_above e.order];exact h
  | lift _ ih => exact .lift (ih l.tail)

theorem Local.path (e : Local I J B) (l : Within I u B) (t : @Path L I u r v) :
    @Path L J u r v := by
  induction t with
  | start => exact .start _
  | next a b ih => exact ih.next (e.next (l.path a) b)

theorem Local.paths (e : Local I J B) (l : Within I u B) :
    @Path L I u r v ↔ @Path L J u r v := ⟨e.path l,e.symm.path (l.change e.order)⟩

end Frame
