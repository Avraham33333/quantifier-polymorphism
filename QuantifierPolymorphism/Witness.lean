import QuantifierPolymorphism.Core
/-! A parameter-free fragment of first-order syntax, specialized to ordered
guard schemas. A Test closes the remaining variables using Boolean operations
and restricted binders. In an Open expression, next passes a free coordinate
to the context (weakening a guard test to a longer tuple). Neither datatype
can contain carrier elements, arbitrary predicates, or a choice function. -/
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false
variable {α : Type}

inductive Test where
  | lit (b : Bool)
  | neg (p : Test)
  | both (p q : Test)
  | either (p q : Test)
  | bind (u : Bool) (p : Test)

def Test.holds (G : Scope α) : Test → Prop
  | lit b => b = true
  | neg p => ¬ p.holds G
  | both p q => p.holds G ∧ q.holds G
  | either p q => p.holds G ∨ q.holds G
  | bind u p => quant u (G []) (fun x => p.holds (down G x))

inductive Open where
  | test (q : Test)
  | both (u v : Open)
  | imp (u v : Open)
  | next (u : Open)

def Open.holds (G : Scope α) : Open → Target α
  | test q, _ => q.holds G
  | both u v, p => u.holds G p ∧ v.holds G p
  | imp u v, p => u.holds G p → v.holds G p
  | next _, [] => False
  | next u, x :: p => u.holds (down G x) p

def Open.width : Open → Nat
  | test _ => 0
  | both u v | imp u v => max u.width v.width
  | next u => u.width + 1

theorem Open.take (u : Open) (G : Scope α) (p : List α) (r : Nat) (h : u.width ≤ r) :
    u.holds G (p.take r) ↔ u.holds G p := by
  induction u generalizing r G p with
  | test => exact Iff.rfl
  | both a b ha hb | imp a b ha hb =>
    simp [width] at h
    simp only [holds, ha G p r (by omega), hb G p r (by omega)]
  | next a ih =>
    cases r with
    | zero => simp [width] at h
    | succ r =>
      cases p with
      | nil => exact Iff.rfl
      | cons x p => exact ih _ _ r (by simpa [width] using h)

def closed (b k : Bool) : Word → Test
  | [] => .lit k
  | c::w => .bind (mode b c) (closed b k w)

@[simp] theorem closed_eval (G : Scope α) (b k : Bool) (w : Word) :
    (closed b k w).holds G ↔ run G w b (constP (k=true)) := by
  induction w generalizing G with
  | nil => exact Iff.rfl
  | cons c w ih =>
    rw [closed, Test.holds, run_cons]
    exact quant_congr fun x _ => ih _

def sameBit (k : Bool) (w : Word) : Test :=
  .both (closed true k w) (.neg (closed false k w))
def D : Word → Nat → Test
  | w, 0 => .either (sameBit true w) (sameBit false w)
  | [], _+1 => .lit false
  | U::w, r+1 => .both (closed true true (U::w)) (.bind false (D w r))
  | E::w, r+1 => .both (.neg (closed false false (E::w))) (.bind false (D w r))
  | C::w, r+1 => .bind true (D w r)

def W : Word → Nat → Open
  | w, 0 => .test (sameBit true w)
  | [], _+1 => .test (.lit false)
  | U::w, r+1 => .next (.imp (.test (D w r)) (W w r))
  | E::w, r+1 => .next (.both (.test (D w r)) (W w r))
  | C::w, r+1 => .next (W w r)

theorem width_bound (w : Word) (r : Nat) : (W w r).width ≤ r := by
  induction r generalizing w with
  | zero => simp [W,Open.width]
  | succ r ih =>
    cases w with
    | nil => simp [W,Open.width]
    | cons c w => cases c <;> simp [W,Open.width,ih]

theorem gap_up {G : Scope α} {w : Word} {P : Target α}
    (h : run G w true P) : run G w true (constP (true=true)) :=
  nested_mono (fun _ _ _ _ => rfl) h
theorem gap_down {G : Scope α} {w : Word} {P : Target α}
    (h : ¬run G w false P) : ¬run G w false (constP (false=true)) :=
  fun hf => h (nested_mono (fun _ _ _ hh => by cases hh) hf)

theorem bit_eval (G : Scope α) (k : Bool) (w : Word) :
    (sameBit k w).holds G ↔ Gap G w (constP (k=true)) := by
  simp [sameBit,Test.holds,Gap]

theorem atZero (G : Scope α) (w : Word) :
    (D w 0).holds G ↔ Gap G w (constP True) ∨ Gap G w (constP False) := by
  rw [D,Test.holds,bit_eval,bit_eval]
  simp

theorem d_of_gap {G : Scope α} {w : Word} {r : Nat} {P : Target α}
    (h : Gap G w (fun p => P (p.take r))) : (D w r).holds G := by
  induction r generalizing w G P with
  | zero =>
    rw [atZero]
    by_cases b : P []
    · left; simpa [constP,b] using h
    · right; simpa [constP,b] using h
  | succ r ih =>
    cases w with
    | nil => simp [Gap] at h
    | cons c w =>
      have sub (x : α)
          (hx : Gap (down G x) w (tailP (fun p => P (p.take (r+1))) x)) :
          (D w r).holds (down G x) := ih (P := tailP P x) hx
      obtain ⟨a,b⟩ := h
      cases c with
      | U =>
        rw [D,Test.holds,closed_eval]
        refine ⟨gap_up a, ?_⟩
        simp only [run_cons,mode,quant,if_true,Classical.not_forall,not_imp] at b
        obtain ⟨x,hx,no⟩ := b
        exact ⟨x,hx,sub x ⟨a x hx,no⟩⟩
      | E =>
        rw [D,Test.holds,Test.holds,closed_eval]
        refine ⟨gap_down b, ?_⟩
        obtain ⟨x,hx,h'⟩ := a
        exact ⟨x,hx,sub x ⟨h',fun y => b ⟨x,hx,y⟩⟩⟩
      | C => exact fun x hx => sub x ⟨a x hx,fun y => b ⟨x,hx,y⟩⟩

theorem gap_of_d {G : Scope α} {w : Word} {r : Nat}
    (h : (D w r).holds G) : Gap G w ((W w r).holds G) := by
  induction r generalizing w G with
  | zero =>
    rw [W]
    change Gap G w (constP ((sameBit true w).holds G))
    rw [bit_eval]
    rw [atZero] at h
    simp only [Bool.true_eq, eq_self] at *
    by_cases b : Gap G w (constP True)
    · simp [b]
    · simpa [b] using h.resolve_left b
  | succ r ih =>
    cases w with
    | nil => cases h
    | cons c w =>
      have hi (x) := @ih (down G x) w
      cases c with
      | U =>
        rw [D,Test.holds,closed_eval] at h
        constructor
        · intro x hx
          by_cases d : (D w r).holds (down G x)
          · exact nested_mono (fun p _ _ hp _ => hp) (hi x d).1
          · exact nested_mono (fun p _ _ _ hd => (d hd).elim) (h.1 x hx)
        · intro yes
          obtain ⟨x,hx,d⟩ := h.2
          exact (hi x d).2 (nested_mono (P:=tailP ((W (U::w) (r+1)).holds G) x) (fun p _ _ hp => hp d) (yes x hx))
      | E =>
        rw [D,Test.holds,Test.holds,closed_eval] at h
        constructor
        · obtain ⟨x,hx,d⟩ := h.2
          exact ⟨x,hx,nested_mono (fun p _ _ hp => ⟨d,hp⟩) (hi x d).1⟩
        · rintro ⟨x,hx,yes⟩
          by_cases d : (D w r).holds (down G x)
          · exact (hi x d).2 (nested_mono (P:=tailP ((W (E::w) (r+1)).holds G) x) (fun p _ _ hp => hp.2) yes)
          · exact h.1 ⟨x,hx,nested_mono (P:=tailP ((W (E::w) (r+1)).holds G) x) (fun p _ _ hp => (d hp.1).elim) yes⟩
      | C =>
        exact ⟨fun x hx => (hi x (h x hx)).1,
          fun ⟨x,hx,hh⟩ => (hi x (h x hx)).2 hh⟩

def Can (G : Scope α) (w : Word) (r : Nat) :=
  ∃ P : Target α, Gap G w (fun p => P (p.take r))

theorem fixed_pair (G : Scope α) (w : Word) (r : Nat) :
    (Can G w r ↔ (D w r).holds G) ∧
    ((D w r).holds G ↔ Gap G w ((W w r).holds G)) := by
  have back : Gap G w ((W w r).holds G) → Can G w r := by
    intro h
    refine ⟨(W w r).holds G, ?_⟩
    have he : (fun p => (W w r).holds G (p.take r)) = (W w r).holds G :=
      funext fun p => propext ((W w r).take G p r (width_bound w r))
    rwa [he]
  have f : Can G w r → (D w r).holds G := fun ⟨_,h⟩ => d_of_gap h
  exact ⟨⟨f,fun h => back (gap_of_d h)⟩,⟨gap_of_d,fun h => f (back h)⟩⟩
end QP
