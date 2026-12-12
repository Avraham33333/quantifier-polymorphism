import Std

/-! ## Core -/

/-! Semantics of ordered guards. A list of Booleans names the universal
positions by true. Histories are in declaration order, starting at index 0.
We allow any carrier. No inhabitance assumption is needed in these proofs. -/
namespace QP
set_option autoImplicit false
set_option grind.warning false
variable {α : Type}

abbrev Scope (α : Type) := List α → α → Prop
abbrev Target (α : Type) := List α → Prop
def down (G : Scope α) (x : α) : Scope α := fun p => G (x :: p)
def tailP (P : Target α) (x : α) : Target α := fun p => P (x :: p)
def constP (b : Prop) : Target α := fun _ => b

def quant (u : Bool) (A F : α → Prop) : Prop :=
  if u then ∀ x, A x → F x else ∃ x, A x ∧ F x

def Phi (G : Scope α) : List Bool → Target α → Prop
  | [], P => P []
  | u :: q, P => quant u (G []) (fun x => Phi (down G x) q (tailP P x))

def Legal (G : Scope α) : List α → Prop
  | [] => True
  | x :: p => G [] x ∧ Legal (down G x) p

theorem quant_congr {u : Bool} {A F H : α → Prop}
    (h : ∀ x, A x → (F x ↔ H x)) : quant u A F ↔ quant u A H := by
  cases u <;> simp [quant] <;> grind

theorem mono {G : Scope α} {q : List Bool} {P Q : Target α}
    (h : ∀ p, p.length = q.length → Legal G p → P p → Q p) :
    Phi G q P → Phi G q Q := by
  induction q generalizing G P Q with
  | nil => exact h [] rfl (by simp [Legal])
  | cons u q ih =>
    have aux (x) (hx : G [] x) : Phi (down G x) q (tailP P x) →
        Phi (down G x) q (tailP Q x) :=
      ih fun p hp hl => h (x::p) (by simp [hp]) ⟨hx, hl⟩
    cases u
    · rintro ⟨x, hx, h'⟩
      exact ⟨x, hx, aux x hx h'⟩
    · exact fun h' x hx => aux x hx (h' x hx)

theorem congrPhi {G : Scope α} {q : List Bool} {P Q : Target α}
    (h : ∀ p, p.length = q.length → Legal G p → (P p ↔ Q p)) :
    Phi G q P ↔ Phi G q Q :=
  ⟨mono (fun p hp hl => (h p hp hl).mp), mono (fun p hp hl => (h p hp hl).mpr)⟩

theorem duality (G : Scope α) (q : List Bool) (P : Target α) :
    ¬ Phi G q P ↔ Phi G (q.map (!·)) (fun p => ¬ P p) := by
  induction q generalizing G P with
  | nil => rfl
  | cons u q ih =>
    cases u <;> simp [Phi, quant, ih, tailP, Classical.not_forall] <;> rfl

theorem allExists (G : Scope α) (n : Nat) (P : Target α) :
    Phi G (List.replicate n false) P ↔ ∃ p, p.length = n ∧ Legal G p ∧ P p := by
  induction n generalizing G P with
  | zero => simp [Phi, Legal]
  | succ n ih =>
    simp only [List.replicate_succ, Phi, quant, Bool.false_eq_true, ite_false, ih]
    constructor
    · rintro ⟨x,h,p,hp,hl,hP⟩
      exact ⟨x::p, by simp [hp], ⟨h,hl⟩,hP⟩
    · rintro ⟨(_ | ⟨x,p⟩),hp,hl,hP⟩
      · simp at hp
      · exact ⟨x,hl.1,p,by simpa using hp,hl.2,hP⟩

theorem allForall (G : Scope α) (n : Nat) (P : Target α) :
    Phi G (List.replicate n true) P ↔ ∀ p, p.length = n → Legal G p → P p := by
  have hh := duality G (List.replicate n true) P
  simp [allExists] at hh
  apply Classical.byContradiction
  intro h
  grind

inductive Role where | U | E | C deriving DecidableEq, Repr
open Role
abbrev Word := List Role
def mode (b : Bool) : Role → Bool | U => true | E => false | C => b
def run (G : Scope α) (w : Word) (b : Bool) := Phi G (w.map (mode b))
def Gap (G : Scope α) (w : Word) (P : Target α) :=
  run G w true P ∧ ¬run G w false P

@[simp] theorem run_nil (G : Scope α) (b : Bool) (P : Target α) :
    run G [] b P ↔ P [] := Iff.rfl
theorem run_cons (G : Scope α) (c : Role) (w : Word) (b : Bool) (P : Target α) :
    run G (c::w) b P ↔ quant (mode b c) (G []) (fun x =>
      run (down G x) w b (tailP P x)) := Iff.rfl

theorem nested_mono {G : Scope α} {w : Word} {b : Bool} {P Q : Target α}
    (h : ∀ p, p.length = w.length → Legal G p → P p → Q p) :
    run G w b P → run G w b Q :=
  mono (fun p hp => h p (by simpa using hp))

theorem run_congr {G : Scope α} {w : Word} {b : Bool} {P Q : Target α}
    (h : ∀ p, p.length = w.length → Legal G p → (P p ↔ Q p)) :
    run G w b P ↔ run G w b Q :=
  congrPhi (fun p hp => h p (by simpa using hp))

def Ser (G : Scope α) (i : Nat) :=
  ∀ p, p.length = i → Legal G p → ∃ x, G p x

theorem ser_zero (G : Scope α) : Ser G 0 ↔ ∃ x, G [] x := by simp [Ser, Legal]
theorem ser_succ (G : Scope α) (i : Nat) :
    Ser G (i+1) ↔ ∀ x, G [] x → Ser (down G x) i := by
  constructor
  · exact fun h x hx p hp hl => h (x::p) (by simp [hp]) ⟨hx,hl⟩
  · rintro h (_ | ⟨x,p⟩) hp hl
    · simp at hp
    · exact h x hl.1 p (by simpa using hp) hl.2

def Local (G : Scope α) (i k : Nat) :=
  ∀ pre post : List Bool, pre.length = i → post.length = k →
    ∀ P, Phi G (pre ++ true::post) P → Phi G (pre ++ false::post) P

theorem local_preservation (G : Scope α) (i k : Nat) : Local G i k ↔ Ser G i := by
  constructor
  · intro h p hp hl
    have eqt : List.replicate i true ++ true :: List.replicate k true =
        List.replicate (i+(k+1)) true := by
      clear h hp
      induction i with
      | zero => simp [List.replicate_succ]
      | succ i ih => rw [List.replicate_succ, List.cons_append, ih, Nat.succ_add, List.replicate_succ]
    have hi := h (List.replicate i true) (List.replicate k true) (by simp) (by simp)
      (constP True) (by rw [eqt, allForall]; exact fun _ _ _ => trivial)
    clear h eqt
    induction i generalizing G p with
    | zero =>
      simp at hp
      subst p
      obtain ⟨x,hx,_⟩ := hi
      exact ⟨x,hx⟩
    | succ i ih =>
      cases p with
      | nil => simp at hp
      | cons x p => exact ih (down G x) p (by simpa using hp) hl.2 (hi x hl.1)
  · induction i generalizing G with
    | zero =>
      intro h pre post hp _ P hh
      simp at hp
      subst pre
      obtain ⟨x,hx⟩ := (ser_zero _).mp h
      exact ⟨x,hx,hh x hx⟩
    | succ i ih =>
      rintro h (_ | ⟨u,pre⟩) post hp hk P hh
      · simp at hp
      · have f (x) (hx : G [] x) :=
          ih _ ((ser_succ _ _).mp h x hx) pre post (by simpa using hp) hk (tailP P x)
        cases u
        · obtain ⟨x,hx,h'⟩ := hh
          exact ⟨x,hx,f x hx h'⟩
        · exact fun x hx => f x hx (hh x hx)

theorem uniform_preservation (G : Scope α) (m : Nat) :
    (∀ w : Word, w.length = m → ∀ P, ¬Gap G w P) ↔ ∀ i, i < m → Ser G i := by
  constructor
  · intro h i hi
    apply (local_preservation G i (m-i-1)).mp
    intro pre post hp hk P ht
    let enc (u : Bool) := if u then U else E
    have he (l : List Bool) (b : Bool) : (l.map enc).map (mode b) = l := by
      induction l with
      | nil => rfl
      | cons u us ih => cases u <;> simp [enc,mode] at * <;> assumption
    let w := pre.map enc ++ C::post.map enc
    have h' := h w (by simp [w,hp,hk]; omega) P
    simp only [Gap, run, w, List.map_append, List.map_cons, mode, he] at h'
    exact Classical.byContradiction (fun hf => h' ⟨ht,hf⟩)
  · intro h w hw P
    subst m
    induction w generalizing G P with
    | nil => simp [Gap]
    | cons c w ih =>
      have f (x) (hx : G [] x) := ih (down G x) (tailP P x)
        (fun i hi => (ser_succ _ _).mp (h (i+1) (by simpa using hi)) x hx)
      obtain ⟨x,hx⟩ := (ser_zero _).mp (h 0 (by simp))
      cases c <;> simp only [Gap,run_cons,quant,mode,ite_true,Bool.false_eq_true,ite_false] at *
        <;> grind

theorem scenario {X S : Type} (A B : X → S → Prop) :
    (∀ P : S → Prop, (∃ x, ∀ s, A x s → P s) →
      ∃ y, A y = B y ∧ ∀ s, B y s → P s) ↔
    ∀ x, ∃ y, A y = B y ∧ ∀ s, B y s → A x s := by
  constructor
  · exact fun h x => h (A x) ⟨x,fun _ hs => hs⟩
  · rintro h P ⟨x,hx⟩
    obtain ⟨y,he,hy⟩ := h x
    exact ⟨y,he,fun s hs => hx s (hy s hs)⟩
end QP

/-! ## Witness -/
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
    · left; unfold constP; simpa [b] using h
    · right; unfold constP; simpa [b] using h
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
        simp only [run_cons,mode,quant,ite_true,Classical.not_forall] at b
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
    simp only [eq_self] at *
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

/-! ## Sizes -/
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false

-- c i charges the i-th guard. Each binder is one additional constructor.
def weight (c : Nat → Nat) : Word → Nat → Nat
  | [], _ => 1
  | _::w, i => 1+c i+weight c w (i+1)
def Test.cost (c : Nat → Nat) : Test → Nat → Nat
  | .lit _, _ => 1
  | .neg p, i => 1+p.cost c i
  | .both p q, i | .either p q, i => 1+p.cost c i+q.cost c i
  | .bind _ p, i => 1+c i+p.cost c (i+1)
def Open.cost (c : Nat → Nat) : Open → Nat → Nat
  | .test q, i => q.cost c i
  | .both p q, i | .imp p q, i => 1+p.cost c i+q.cost c i
  | .next p, i => 1+p.cost c (i+1)

theorem closed_size (c : Nat → Nat) (w : Word) (b k : Bool) (i : Nat) :
    (closed b k w).cost c i=weight c w i := by
  induction w generalizing i <;> simp_all [closed,Test.cost,weight]
theorem weight_pos (c : Nat → Nat) (w : Word) (i : Nat) : 1 ≤ weight c w i := by
  cases w <;> simp [weight] <;> omega
theorem d_size (c : Nat → Nat) (w : Word) (r i : Nat) (n : Nat) (h : weight c w i ≤ n) :
    (D w r).cost c i ≤ (10+4*w.length)*n := by
  induction w generalizing r i with
  | nil =>
    have := weight_pos c [] i
    cases r <;> simp only [D,sameBit,Test.cost,closed_size,List.length_nil] <;> omega
  | cons a w ih =>
    have e : (10+4*(a::w).length)*n=(10+4*w.length)*n+4*n := by
      rw [show 10+4*(a::w).length=10+4*w.length+4 by simp; omega,Nat.add_mul]
    rw [e]
    have p := weight_pos c (a::w) i
    have g : weight c w (i+1) ≤ n := by rw [weight] at h; omega
    cases r with
    | zero => simp only [D,sameBit,Test.cost,closed_size]; rw [Nat.add_mul]; omega
    | succ r =>
      have j := ih r (i+1) g
      cases a <;> simp only [D,Test.cost,closed_size,weight] at * <;> omega
theorem w_size (c : Nat → Nat) (w : Word) (r i : Nat) (n : Nat) (h : weight c w i ≤ n) :
    (W w r).cost c i ≤ (w.length+1)*((12+4*w.length)*n) := by
  induction w generalizing r i with
  | nil =>
    have := weight_pos c [] i
    cases r <;> simp only [W,sameBit,Open.cost,Test.cost,closed_size,List.length_nil] <;> omega
  | cons a w ih =>
    have g : weight c w (i+1) ≤ n := by rw [weight] at h; omega
    have p := weight_pos c (a::w) i
    have e : (12+4*(a::w).length)*n=(12+4*w.length)*n+4*n := by
      rw [show 12+4*(a::w).length=12+4*w.length+4 by simp; omega,Nat.add_mul]
    rw [e,List.length_cons,Nat.succ_mul (w.length+1),Nat.mul_add (w.length+1)]
    have l : (12+4*w.length)*n=(10+4*w.length)*n+2*n := by
      rw [show 12+4*w.length=10+4*w.length+2 by omega,Nat.add_mul]
    cases r with
    | zero => simp only [W,sameBit,Open.cost,Test.cost,closed_size]; rw [l]; omega
    | succ r =>
      have j := ih r (i+1) g
      have d := d_size c w r (i+1) n g
      cases a <;> simp only [W,Open.cost] <;> omega
end QP

/-! ## Depth -/
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false
variable {α : Type}

-- Exactly the two subsequences in (13) of the manuscript.
def Triple (w : Word) := [E,U,C].Sublist w ∨ [U,E,C].Sublist w
instance (w : Word) : Decidable (Triple w) := by unfold Triple; infer_instance

-- Peel off one position while a triple remains. The number peeled is
-- the one-based index of the latest possible start, or zero.
def depth : Word → Nat
  | [] => 0
  | c::w => if Triple (c::w) then depth w + 1 else 0

theorem depth_pos (w : Word) : 0 < depth w ↔ Triple w := by
  cases w with
  | nil => simp [depth,Triple]
  | cons c w => simp [depth]; split <;> simp_all

theorem depth_start (w : Word) (i : Nat) : i < depth w ↔ Triple (w.drop i) := by
  induction w generalizing i with
  | nil => simp [depth,Triple]
  | cons c w ih =>
    cases i with
    | zero => simp [depth_pos]
    | succ i =>
      rw [depth,List.drop_succ_cons,← ih]
      split
      · omega
      · rename_i h
        have hd : ¬ 0 < depth w := fun e =>
          h (((depth_pos _).mp e).imp (List.Sublist.cons c) (List.Sublist.cons c))
        omega

theorem sub1 (a : Role) (w : Word) : [a].Sublist w ↔ a ∈ w := by simp
theorem sub2 (a b c : Role) (w : Word) :
    [a,b].Sublist (c::w) ↔ [a,b].Sublist w ∨ a=c ∧ b∈w := by
  rw [List.sublist_cons_iff]; simp [and_assoc]
theorem sub3 (a b d c : Role) (w : Word) :
    [a,b,d].Sublist (c::w) ↔ [a,b,d].Sublist w ∨ a=c ∧ [b,d].Sublist w := by
  rw [List.sublist_cons_iff]; simp [and_assoc]
theorem triple_iff (w : Word) :
    Triple w ↔ [E,C].Sublist w ∧ [U,C].Sublist w := by
  induction w with
  | nil => simp [Triple]
  | cons c w ih =>
    have first (a : Role) (h : [a,C].Sublist w) : C ∈ w :=
      h.subset (by simp)
    unfold Triple at *
    cases c <;> simp only [sub3,sub2] <;> grind

theorem agree_noC (G : Scope α) (w : Word) (h : C ∉ w) (P : Target α) :
    run G w true P ↔ run G w false P := by
  have H : w.map (mode true) = w.map (mode false) :=
    List.map_congr_left fun c hc => by cases c <;> first | rfl | contradiction
  simp only [run,H]

theorem top_case (G : Scope α) (w : Word) (h : ¬[E,C].Sublist w)
    (P : Target α) (a : run G w true P) (b : run G w false (constP True)) :
    run G w false P := by
  induction w generalizing G P with
  | nil => exact a
  | cons c w ih =>
    have h' : ¬[E,C].Sublist w := fun z => h (z.cons c)
    cases c with
    | E =>
      apply (agree_noC _ _ _ _).mp a
      simpa [sub2] using (show C ∉ w from fun hc => h ((sub2 ..).mpr (.inr ⟨rfl,hc⟩)))
    | U => exact fun x hx => ih _ h' _ (a x hx) (b x hx)
    | C =>
      obtain ⟨x,hx,b'⟩ := b
      exact ⟨x,hx,ih _ h' _ (a x hx) b'⟩

theorem forced_false (G : Scope α) (w : Word) (h : ¬[U,C].Sublist w)
    (P : Target α) (a : run G w true P) (b : ¬run G w false P) :
    run G w true (constP False) := by
  induction w generalizing G P with
  | nil => exact (b a).elim
  | cons c w ih =>
    have h' : ¬[U,C].Sublist w := fun z => h (z.cons c)
    cases c with
    | U =>
      apply False.elim ∘ b
      exact (agree_noC _ _ (by simp; exact fun hc => h ((sub2 ..).mpr (.inr ⟨rfl,hc⟩))) _).mp a
    | E =>
      obtain ⟨x,hx,a'⟩ := a
      exact ⟨x,hx,ih _ h' _ a' (fun bb => b ⟨x,hx,bb⟩)⟩
    | C => exact fun x hx => ih _ h' _ (a x hx) (fun bb => b ⟨x,hx,bb⟩)

theorem constants {G : Scope α} {w : Word} {P : Target α} (h : ¬Triple w)
    (g : Gap G w P) : Gap G w (constP True) ∨ Gap G w (constP False) := by
  by_cases a : [E,C].Sublist w
  · have b : ¬[U,C].Sublist w := fun e => h ((triple_iff w).mpr ⟨a,e⟩)
    exact .inr ⟨forced_false G w b P g.1 g.2, fun x =>
      g.2 (nested_mono (fun _ _ _ hf => False.elim hf) x)⟩
  · exact .inl ⟨nested_mono (fun _ _ _ _ => trivial) g.1,
      fun x => g.2 (top_case G w a P g.1 x)⟩

theorem sharpD {G : Scope α} {w : Word} {P : Target α} (g : Gap G w P) :
    (D w (depth w)).holds G := by
  induction w generalizing G P with
  | nil => exact (g.2 g.1).elim
  | cons c w ih =>
    rw [depth]
    split
    · obtain ⟨a,b⟩ := g
      cases c with
      | U =>
        rw [D,Test.holds,closed_eval]
        refine ⟨gap_up a, ?_⟩
        simp only [run_cons,mode,quant,ite_true,Classical.not_forall] at b
        obtain ⟨x,hx,no⟩ := b
        exact ⟨x,hx,ih (G:=down G x) (P:=tailP P x) ⟨a x hx,no⟩⟩
      | E =>
        rw [D,Test.holds,Test.holds,closed_eval]
        refine ⟨gap_down b, ?_⟩
        obtain ⟨x,hx,h'⟩ := a
        exact ⟨x,hx,ih (G:=down G x) (P:=tailP P x) ⟨h',fun y => b ⟨x,hx,y⟩⟩⟩
      | C => exact fun x hx => ih (G:=down G x) (P:=tailP P x) ⟨a x hx,fun y => b ⟨x,hx,y⟩⟩
    · rename_i h; exact (atZero ..).mpr (constants h g)

def Supported (G : Scope α) (n : Nat) (I : Nat → Prop) (P : Target α) :=
  ∀ p q, p.length = n → q.length = n → Legal G p → Legal G q →
    (∀ i, I i → p[i]? = q[i]?) → (P p ↔ P q)

theorem least_upper {G : Scope α} {w : Word} {P : Target α} {I : Nat → Prop}
    (h : ∀ i, i < depth w → I i) (g : Gap G w P) :
    Gap G w ((W w (depth w)).holds G) ∧
    Supported G w.length I ((W w (depth w)).holds G) := by
  refine ⟨gap_of_d (sharpD g), ?_⟩
  intro p q _ _ _ _ he
  have hh : p.take (depth w) = q.take (depth w) := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_take]
    split
    · exact he i (h i (by assumption))
    · rfl
  rw [← Open.take _ G p _ (width_bound w _), hh, Open.take _ _ _ _ (width_bound w _)]
end QP

/-! ## Lower -/
/-! Two-element obstructions, including omission of an earlier changed
coordinate. A switch forces two opposite bit patterns on the same pair. -/
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false
abbrev BS := Scope Bool
abbrev BP := Target Bool

def binaryNode (allow : Bool → Prop) (child : Bool → BS) : BS
  | [], x => allow x
  | x::p, y => child x p y

@[simp] theorem down_node (A : Bool → Prop) (B : Bool → BS) (x : Bool) :
    down (binaryNode A B) x = B x := rfl

def force (G : BS) := binaryNode (· = false) (fun _ => G)
def fork (A B : BS) := binaryNode (fun _ => True) (fun x => if x then B else A)
def stop : BS := fun _ _ => False

@[simp] theorem force_legal (G : BS) (p : List Bool) :
    Legal (force G) (false::p) ↔ Legal G p := by simp [Legal,force,binaryNode]
theorem force_run (G : BS) (c : Role) (w : Word) (b : Bool) (P : BP) :
    run (force G) (c::w) b P ↔ run G w b (tailP P false) := by
  rw [run_cons]
  cases h : mode b c <;> simp [quant,force,binaryNode]
theorem fork_run (A B : BS) (c : Role) (w : Word) (b : Bool) (P : BP) :
    run (fork A B) (c::w) b P ↔
      if mode b c then run A w b (tailP P false) ∧ run B w b (tailP P true)
      else run A w b (tailP P false) ∨ run B w b (tailP P true) := by
  rw [run_cons]
  cases h : mode b c <;> simp [quant,fork,binaryNode,Bool.forall_bool,Bool.exists_bool]

def line : Word → BS
  | [] => stop
  | _::w => force (line w)
def bitsPath (w : Word) := List.replicate w.length false
@[simp] theorem path_cons (c : Role) (w : Word) : bitsPath (c::w) = false::bitsPath w := by
  simp [bitsPath,List.replicate_succ]
@[simp] theorem line_legal (w : Word) : Legal (line w) (bitsPath w) := by
  induction w <;> simp_all [line,Legal,bitsPath,force,binaryNode,List.replicate_succ]
@[simp] theorem line_run (w : Word) (b : Bool) (P : BP) :
    run (line w) w b P ↔ P (bitsPath w) := by
  induction w generalizing P with
  | nil => exact Iff.rfl
  | cons c w ih => rw [line,force_run,ih,path_cons]; rfl

theorem deadScope (w : Word) (h : C ∈ w) :
    ∃ G : BS, ∀ b P, run G w b P ↔ b=true := by
  induction w with
  | nil => contradiction
  | cons c w ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨stop,by intro b P; cases b <;> simp [run_cons,mode,quant,stop]⟩
    · obtain ⟨G,hG⟩ := ih h
      exact ⟨force G, by intro b P; rw [force_run,hG]⟩

-- With a UC tail obtain (p,false); with EC obtain (true,p).
theorem kill (w : Word) (u : Bool)
    (h : [if u then U else E,C].Sublist w) :
    ∃ G : BS, Legal G (bitsPath w) ∧ ∀ b P, run G w b P ↔
      if b=u then P (bitsPath w) else b=true := by
  induction w with
  | nil => simp at h
  | cons c w ih =>
    rcases (sub2 ..).mp h with h|⟨rfl,hmem⟩
    · obtain ⟨G,hl,hG⟩ := ih h
      refine ⟨force G, by simp [hl], ?_⟩
      intro b P
      rw [force_run,hG,path_cons]; rfl
    · obtain ⟨G,hG⟩ := deadScope w hmem
      refine ⟨fork (line w) G, ?_, ?_⟩
      · rw [path_cons]; exact ⟨trivial, line_legal w⟩
      · intro b P; rw [fork_run,path_cons]
        cases u <;> cases b <;> simp [mode,hG,tailP]

structure Switch (w : Word) (a b : List Bool) (G H : BS) : Prop where
  different : a ≠ b
  sizeA : a.length = w.length
  sizeB : b.length = w.length
  legalG : Legal G a ∧ Legal G b
  legalH : Legal H a ∧ Legal H b
  gapG : ∀ P, Gap G w P ↔ P a ∧ ¬P b
  gapH : ∀ P, Gap H w P ↔ P b ∧ ¬P a

theorem switches (c : Role) (w : Word)
    (h : (c=E ∧ [U,C].Sublist w) ∨ (c=U ∧ [E,C].Sublist w)) :
    ∃ G H, Switch (c::w) (false::bitsPath w) (true::bitsPath w) G H := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · obtain ⟨G,hl,hG⟩ := kill w true h
    exact ⟨fork G (line w), fork (line w) G, by
      constructor
      · simp
      · simp [bitsPath]
      · simp [bitsPath]
      · exact ⟨⟨trivial,hl⟩,⟨trivial,line_legal _⟩⟩
      · exact ⟨⟨trivial,line_legal _⟩,⟨trivial,hl⟩⟩
      all_goals intro P; simp [Gap,fork_run,mode,hG,tailP]; grind⟩
  · obtain ⟨G,hl,hG⟩ := kill w false h
    exact ⟨fork (line w) G, fork G (line w), by
      constructor
      · simp
      · simp [bitsPath]
      · simp [bitsPath]
      · exact ⟨⟨trivial,line_legal _⟩,⟨trivial,hl⟩⟩
      · exact ⟨⟨trivial,hl⟩,⟨trivial,line_legal _⟩⟩
      all_goals intro P; simp [Gap,fork_run,mode,hG,tailP]; grind⟩

theorem any_switch (w : Word) (h : Triple w) : ∃ a b G H, Switch w a b G H := by
  induction w with
  | nil => simp [Triple] at h
  | cons c w ih =>
    by_cases hw : Triple w
    · obtain ⟨a,b,G,H,s⟩ := ih hw
      refine ⟨false::a,false::b,force G,force H,?_⟩
      constructor
      · simp [s.different]
      · simp [s.sizeA]
      · simp [s.sizeB]
      · simp [s.legalG.1,s.legalG.2]
      · simp [s.legalH.1,s.legalH.2]
      · intro P; simp only [Gap,force_run]; exact s.gapG _
      · intro P; simp only [Gap,force_run]; exact s.gapH _
    · refine ⟨_,_,switches c w ?_⟩
      simp only [Triple,sub3] at h hw
      grind

def Clash (w : Word) (i : Nat) :=
  ∃ G : BS, (∃ P, Gap G w P) ∧ ∀ P, Gap G w P →
    ∃ a b, a.length = w.length ∧ b.length = w.length ∧ Legal G a ∧ Legal G b ∧
      (∀ j, j ≠ i → a[j]? = b[j]?) ∧ P a ∧ ¬P b

theorem clash_zero (c : Role) (w : Word) (h : Triple (c::w)) : Clash (c::w) 0 := by
  by_cases hc : c=C
  · subst c
    have hw : Triple w := by simpa [Triple,sub3] using h
    obtain ⟨a,b,G,H,s⟩ := any_switch w hw
    have g (P : BP) : Gap (fork G H) (C::w) P ↔
        (P (false::a) ∧ ¬P (false::b)) ∧ (P (true::b) ∧ ¬P (true::a)) := by
      change _ ↔ (_ ∧ _) ∧ (_ ∧ _)
      have h₀ := s.gapG (tailP P false)
      have h₁ := s.gapH (tailP P true)
      simp [Gap,fork_run,mode,tailP] at h₀ h₁ ⊢
      grind
    refine ⟨fork G H,⟨fun p => p = false::a ∨ p = true::b, (g _).mpr ?_⟩,?_⟩
    · simp [s.different, Ne.symm s.different]
    · intro P hp
      exact ⟨false::a,true::a,by simp [s.sizeA],by simp [s.sizeA],
        ⟨trivial,s.legalG.1⟩,⟨trivial,s.legalH.1⟩,by intro j hj; cases j <;> simp_all,
        ((g _).mp hp).1.1, ((g _).mp hp).2.2⟩
  · have hh : (c=E ∧ [U,C].Sublist w) ∨ (c=U ∧ [E,C].Sublist w) := by
      have hs := (triple_iff _).mp h
      cases c <;> simp [sub2] at * <;> grind
    obtain ⟨G,H,s⟩ := switches c w hh
    refine ⟨G,⟨fun p => p = false::bitsPath w,(s.gapG _).mpr ⟨rfl,by simp⟩⟩,?_⟩
    intro P hp
    exact ⟨_,_,s.sizeA,s.sizeB,s.legalG.1,s.legalG.2,
      by intro j hj; cases j <;> simp_all, (s.gapG _).mp hp⟩

theorem clash (w : Word) (i : Nat) (hi : i < depth w) : Clash w i := by
  induction w generalizing i with
  | nil => simp [depth] at hi
  | cons c w ih =>
    cases i with
    | zero => exact clash_zero c w ((depth_pos _).mp hi)
    | succ i =>
      obtain ⟨G,⟨P,hp⟩,ob⟩ := ih i (by rw [depth] at hi; split at hi <;> omega)
      refine ⟨force G,⟨fun p => P p.tail,?_⟩,?_⟩
      · simp only [Gap,force_run]; exact hp
      · intro Q h
        simp only [Gap,force_run] at h
        obtain ⟨a,b,ha,hb,la,lb,e,t⟩ := ob (tailP Q false) h
        exact ⟨false::a,false::b,by simp [ha],by simp [hb],by simp [la],by simp [lb],
          by intro j hj; cases j with
             | zero => rfl
             | succ j => exact e j (by omega), t⟩

def Sufficient (w : Word) (I : Nat → Prop) :=
  ∀ (α : Type) [Nonempty α] (G : Scope α) (P : Target α), Gap G w P →
    ∃ Q, Gap G w Q ∧ Supported G w.length I Q

theorem least_support (w : Word) (I : Nat → Prop) :
    Sufficient w I ↔ ∀ i, i < depth w → I i := by
  constructor
  · intro h i hi
    obtain ⟨G,⟨P,g⟩,ob⟩ := clash w i hi
    obtain ⟨Q,hq,s⟩ := h Bool G P g
    obtain ⟨a,b,ha,hb,la,lb,e,t,f⟩ := ob Q hq
    exact Classical.byContradiction fun hn => f ((s a b ha hb la lb (fun j hj =>
      e j (fun eq => hn (eq ▸ hj)))).mp t)
  · intro h α _ G P g
    exact ⟨_,least_upper h g⟩
end QP

/-! ## Patterns -/
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false

def LAlt (w : Word) := [U,E].Sublist w ∨ [C,E].Sublist w
def RAlt (w : Word) := [E,U].Sublist w ∨ [C,U].Sublist w
def Hard (w : Word) := Triple w ∧ LAlt w ∧ RAlt w
instance (w : Word) : Decidable (Hard w) := by unfold Hard LAlt RAlt; infer_instance

-- Enumerate interleavings, allowing a shared occurrence for equal letters.
def merges : Nat → Word → Word → List Word
  | 0, _, _ => [[]]
  | _+1, [], v => [v]
  | _+1, u, [] => [u]
  | n+1, a::u, b::v =>
    (merges n u (b::v)).map (a::·) ++ (merges n (a::u) v).map (b::·) ++
      (if a=b then (merges n u v).map (a::·) else [])

theorem merge_cover (n : Nat) {s t w : Word}
    (hs : s.Sublist w) (ht : t.Sublist w) :
    ∃ u ∈ merges n s t, u.Sublist w := by
  induction w generalizing s t n with
  | nil =>
    have se := List.sublist_nil.mp hs
    have te := List.sublist_nil.mp ht
    subst s t; cases n <;> simp [merges]
  | cons c w ih =>
    cases n with
    | zero => simp [merges]
    | succ n =>
      cases s with
      | nil => exact ⟨t,by simp [merges],ht⟩
      | cons a s =>
        cases t with
        | nil => exact ⟨a::s,by simp [merges],hs⟩
        | cons b t =>
          rcases List.sublist_cons_iff.mp hs with hs|⟨s',e,hs⟩
          · rcases List.sublist_cons_iff.mp ht with ht|⟨t',e,ht⟩
            · obtain ⟨u,hm,h⟩ := ih (n+1) hs ht
              exact ⟨u,hm,h.cons c⟩
            · cases e
              obtain ⟨u,hm,h⟩ := ih n hs ht
              exact ⟨_,List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hm)),h.cons_cons c⟩
          · cases e
            rcases List.sublist_cons_iff.mp ht with ht|⟨t',e,ht⟩
            · obtain ⟨u,hm,h⟩ := ih n hs ht
              exact ⟨_,List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hm)),h.cons_cons c⟩
            · cases e
              obtain ⟨u,hm,h⟩ := ih n hs ht
              refine ⟨_,?_,h.cons_cons c⟩
              rw [merges,ite_eq_left rfl]
              exact List.mem_append_right _ (List.mem_map_of_mem hm)

inductive Kind where | first | second | third deriving DecidableEq, Repr
def base : Kind → Word
  | .first => [E,U,E,C]
  | .second => [E,U,C,E]
  | .third => [C,U,E,C]
def flip : Role → Role | U => E | E => U | C => C
def pattern (k : Kind) (dual : Bool) := if dual then (base k).map flip else base k
def keys : List (Kind × Bool) :=
  [(.first,false),(.first,true),(.second,false),(.second,true),(.third,false),(.third,true)]
def Covered (w : Word) := ∃ p ∈ keys, (pattern p.1 p.2).Sublist w
instance (w : Word) : Decidable (Covered w) := by unfold Covered; infer_instance

theorem merge_use {s t w : Word} (hs : s.Sublist w) (ht : t.Sublist w)
    (h : ∀ u ∈ merges 6 s t, Covered u) : Covered w := by
  obtain ⟨u,hm,hu⟩ := merge_cover 6 hs ht
  obtain ⟨p,hp,he⟩ := h u hm
  exact ⟨p,hp,he.trans hu⟩

theorem hard_up {s t : Word} (h : Hard s) (i : s.Sublist t) : Hard t :=
  ⟨h.1.imp (·.trans i) (·.trans i),h.2.1.imp (·.trans i) (·.trans i),
    h.2.2.imp (·.trans i) (·.trans i)⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem coverage (w : Word) :
    Hard w ↔ ∃ k d, (pattern k d).Sublist w := by
  constructor
  · intro h
    suffices Covered w by
      obtain ⟨⟨k,d⟩,_,hs⟩ := this
      exact ⟨k,d,hs⟩
    rcases h.1 with a|a
    · rcases h.2.1 with b|b <;> exact merge_use a b (by decide)
    · rcases h.2.2 with b|b <;> exact merge_use a b (by decide)
  · rintro ⟨k,d,h⟩
    exact hard_up (by cases k <;> cases d <;> decide) h

theorem minimum (w : Word) (h : Hard w) : 4 ≤ w.length := by
  obtain ⟨k,d,i⟩ := (coverage w).mp h
  have le := i.length_le
  cases k <;> cases d <;> exact le

theorem noLeft (w : Word) (h : ¬LAlt w) {c : Role} (hc : mode true c = true)
    (hw : ∃ v, w = c::v) : E ∉ w := by
  obtain ⟨v,rfl⟩ := hw
  cases c <;> simp [mode,LAlt,sub2] at * <;> grind
end QP

/-! ## Chains -/
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false
variable {A L : Type}

abbrev Rel (A : Type) := A → A → Prop
def play (R : L → Rel A) : List L → Word → Bool → A → (A → Prop) → Prop
  | l::ls, c::w, b, x, p =>
      quant (mode b c) (R l x) (fun y => play R ls w b y p)
  | _, _, _, x, p => p x

def Fits (R : L → Rel A) (ls : List L) (w : Word) (x : A) (p : A → Prop) :=
  play R ls w true x p ∧ ¬ play R ls w false x p

def seqScope (R : L → Rel A) : List L → A → Scope A
  | [], _, _, _ => False
  | l::_, x, [], y => R l x y
  | _::ls, _, x::xs, y => seqScope R ls x xs y

def finalP (x : A) (P : A → Prop) : Target A := fun p => P (p.getLastD x)
theorem chain_run (R : L → Rel A) (ls : List L) (w : Word) (b : Bool)
    (x : A) (p : A → Prop) (h : ls.length = w.length) :
    run (seqScope R ls x) w b (finalP x p) ↔ play R ls w b x p := by
  induction w generalizing ls x with
  | nil => cases ls <;> simp_all [play,finalP]
  | cons c w ih =>
    cases ls with
    | nil => simp at h
    | cons l ls =>
      rw [run_cons,play]
      apply quant_congr (A := R l x)
      intro y _
      have ht : tailP (finalP x p) y = finalP y p := by
        funext u; cases u <;> rfl
      rw [ht]
      exact ih ls y (by simpa using h)

theorem fits_gap (R : L → Rel A) (ls : List L) (w : Word) (x : A) (p : A → Prop)
    (h : ls.length = w.length) :
    Fits R ls w x p ↔ Gap (seqScope R ls x) w (finalP x p) := by
  simp only [Fits,Gap,chain_run R ls w _ x p h]

inductive Padding (idle : L) : Word → List L → Word → List L → Prop
  | nil : Padding idle [] [] [] []
  | keep {s v t z} (c : Role) (l : L) : Padding idle s v t z →
      Padding idle (c::s) (l::v) (c::t) (l::z)
  | skip {s v t z} (c : Role) : Padding idle s v t z →
      Padding idle s v (c::t) (idle::z)

theorem pad {s t : Word} (idle : L) (v : List L) (h : s.Sublist t)
    (len : v.length = s.length) : ∃ z, Padding idle s v t z := by
  induction h generalizing v with
  | slnil => simp at len; subst v; exact ⟨_,.nil⟩
  | cons c h ih =>
    obtain ⟨z,hz⟩ := ih v len
    exact ⟨_,.skip c hz⟩
  | cons_cons c h ih =>
    cases v with
    | nil => simp at len
    | cons a v =>
      obtain ⟨z,hz⟩ := ih v (by simpa using len)
      exact ⟨_,.keep c a hz⟩

theorem Padding.sizes {s v t z} {idle : L} (h : Padding idle s v t z) :
    z.length = t.length ∧ v.length = s.length := by
  induction h <;> simp_all

theorem Padding.play_eq {s v t z} {idle : L} (h : Padding idle s v t z)
    (R : L → Rel A) (e : ∀ x y, R idle x y ↔ y=x)
    (b : Bool) (x : A) (p : A → Prop) :
    play R z t b x p ↔ play R v s b x p := by
  induction h generalizing x with
  | nil => rfl
  | keep c l h ih => rw [play,play]; exact quant_congr fun y _ => ih y
  | skip c h ih =>
    rw [play]
    cases hv : mode b c <;> simp [quant,e,ih]

theorem Padding.gap_eq {s v t z} {idle : L} (h : Padding idle s v t z)
    (R : L → Rel A) (e : ∀ x y, R idle x y ↔ y=x)
    (x : A) (p : A → Prop) :
    Fits R z t x p ↔ Fits R v s x p := by simp only [Fits,h.play_eq R e]

theorem play_dual (R : L → Rel A) (ls : List L) (w : Word) (b : Bool)
    (x : A) (P : A → Prop) :
    play R ls (w.map flip) b x P ↔ ¬play R ls w (!b) x (fun y => ¬P y) := by
  induction w generalizing ls x with
  | nil => cases ls <;> simp [play]
  | cons c w ih =>
    cases ls with
    | nil => simp [play]
    | cons l ls =>
      cases c <;> cases b <;> simp [play,flip,mode,quant,ih,Classical.not_forall]

theorem fits_dual (R : L → Rel A) (ls : List L) (w : Word) (x : A) (P : A → Prop) :
    Fits R ls (w.map flip) x P ↔ Fits R ls w x (fun y => ¬P y) := by
  simp [Fits,play_dual,and_comm]

/-- First-order logic with equality, one relation symbol per type index,
and one distinguished constant. An atom uses two terms; unary and nullary
symbols can be coded by ignoring arguments. -/
inductive Term where
  | var (i : Nat)
  | point
inductive FO (L : Type) where
  | eq (s t : Term)
  | rel (l : L) (s t : Term)
  | neg (f : FO L)
  | and (f g : FO L)
  | ex (f : FO L)
def Term.val (x : A) (a : Nat → A) : Term → A
  | var i => a i
  | point => x
def push (a : Nat → A) (x : A) : Nat → A | 0 => x | i+1 => a i

def FO.eval (D : A → Prop) (R : L → Rel A) (x : A) : FO L → (Nat → A) → Prop
  | eq s t, a => s.val x a = t.val x a
  | rel l s t, a => R l (s.val x a) (t.val x a)
  | neg f, a => ¬ f.eval D R x a
  | and f g, a => f.eval D R x a ∧ g.eval D R x a
  | ex f, a => ∃ y, D y ∧ f.eval D R x (push a y)

theorem FO.symmetry (R : L → Rel A) (x : A) (σ : A → A) (inv : ∀ y, σ (σ y)=y)
    (ox : σ x=x) (iso : ∀ l u v, R l (σ u) (σ v) ↔ R l u v)
    (f : FO L) (a : Nat → A) :
    f.eval (fun _ => True) R x (σ ∘ a) ↔ f.eval (fun _ => True) R x a := by
  have ht (t : Term) (v : Nat → A) : t.val x (σ ∘ v) = σ (t.val x v) := by
    cases t <;> simp [Term.val,ox]
  induction f generalizing a with
  | eq s t =>
    rw [eval,eval,ht,ht]
    exact ⟨fun h => by simpa only [inv] using congrArg σ h,congrArg σ⟩
  | rel l s t => rw [eval,eval,ht,ht,iso]
  | neg f ih => simp only [eval,ih]
  | and f g h k => simp only [eval,h,k]
  | ex f ih =>
    have aux (y) : push (σ ∘ a) (σ y) = σ ∘ push a y := by funext i; cases i <;> rfl
    simp only [eval,true_and]
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨σ y,(ih _).mp ?_⟩
      rwa [← aux,inv]
    · rintro ⟨y,hy⟩
      exact ⟨σ y,by rw [aux]; exact (ih _).mpr hy⟩
end QP

/-! ## Unary -/
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false

namespace Small
abbrev V := Option Bool
inductive Label where | idle | pick | scen | answer
open Label
def R : Label → Rel V
  | idle, x, y => y=x
  | pick, _, _ => True
  | scen, x, s => if x=none then s≠none else s=x ∨ s=none
  | answer, s, y => s≠none ∧ y=s
def swap : V → V := Option.map (!·)
def stages := [pick,scen,answer]
theorem allV (P : V → Prop) :
    (∀ x, P x) ↔ P none ∧ P (some false) ∧ P (some true) := by
  constructor
  · exact fun h => ⟨h _,h _,h _⟩
  · rintro ⟨a,b,c⟩ (_|(_|_)) <;> assumption
theorem exV (P : V → Prop) :
    (∃ x, P x) ↔ P none ∨ P (some false) ∨ P (some true) := by
  rw [← Classical.not_forall_not,allV]; grind
theorem baseGap (P : V → Prop) :
    Fits R stages [E,U,C] none P ↔ ¬(P (some false) ↔ P (some true)) := by
  simp [Fits,play,mode,quant,stages,allV,exV,R]
  <;> grind
theorem obstruction (w : Word) (h : Triple w) :
    ∃ ls : List Label, ls.length=w.length ∧ (∃ P, Fits R ls w none P) ∧
    ∀ f : FO Label, ¬ Fits R ls w none (fun y => f.eval (fun _ => True) R none (fun _ => y)) := by
  have h0 : ∃ v : Word, v.Sublist w ∧ v.length=3 ∧
      ∀ P, Fits R stages v none P ↔ ¬(P (some false) ↔ P (some true)) := by
    rcases h with h|h
    · exact ⟨_,h,rfl,baseGap⟩
    · refine ⟨_,h,rfl,fun P => ?_⟩
      change Fits R stages ([E,U,C].map flip) none P ↔ _
      rw [fits_dual,baseGap]; grind
  obtain ⟨v,sub,n,hv⟩ := h0
  obtain ⟨ls,p⟩ := pad idle stages sub n.symm
  have he := fun P => (p.gap_eq R (fun _ _ => Iff.rfl) none P).trans (hv P)
  refine ⟨ls,p.sizes.1,⟨(· = some true),(he _).mpr (by simp)⟩,fun f g => ?_⟩
  apply (he _).mp g
  exact FO.symmetry R none swap (by rintro (_|(_|_)) <;> rfl) rfl
    (by rintro (_|_|_|_) (_|(_|_)) (_|(_|_)) <;> simp [R,swap]) f (fun _ => some true)
end Small

def UnaryDef (w : Word) :=
  ∀ (A L : Type) (R : L → Rel A) (ls : List L) (x : A), ls.length=w.length →
    (∃ P, Fits R ls w x P) → ∃ f : FO L,
      Fits R ls w x (fun y => f.eval (fun _ => True) R x (fun _ => y))

theorem unary_boundary (w : Word) : UnaryDef w ↔ depth w = 0 := by
  rw [← Nat.le_zero,← Nat.not_lt,depth_pos]
  constructor
  · intro u h
    obtain ⟨ls,n,g,hf⟩ := Small.obstruction w h
    obtain ⟨f,h⟩ := u _ _ _ _ _ n g
    exact hf f h
  · rintro h A L R ls x n ⟨P,g⟩
    rcases constants h ((fits_gap _ _ _ _ _ n).mp g) with a|a
    · refine ⟨.eq .point .point,(fits_gap _ _ _ _ _ n).mpr ?_⟩
      simp only [FO.eval,Term.val,eq_self]; exact a
    · refine ⟨.neg (.eq .point .point),(fits_gap _ _ _ _ _ n).mpr ?_⟩
      simp only [FO.eval,Term.val,eq_self,not_true_eq_false]; exact a
end QP

/-! ## Applications -/
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false

-- Return to the original quantifiers over decision, scenario and response.
section Planning
variable {X S Y : Type} (B : X → S → Prop) (R : X → S → Y → Prop)
def active (x : X) (s : S) := B x s ∧ ∃ y, R x s y

theorem scenario_full :
    (∀ P : S → Prop, (∃ x, ∀ s, B x s → ∀ y, R x s y → P s) →
       ∃ z, ∀ s, B z s → ∃ y, R z s y ∧ P s) ↔
     ∀ x, ∃ z, active B R z=B z ∧ ∀ s, B z s → active B R x s := by
  have l (P : S → Prop) (x : X) :
      (∀ s, B x s → ∀ y, R x s y → P s) ↔ ∀ s, active B R x s → P s :=
    ⟨fun h s ⟨i,y,j⟩ => h s i y j, fun h s i y j => h s ⟨i,y,j⟩⟩
  have r (P : S → Prop) (x : X) :
      (∀ s, B x s → ∃ y, R x s y ∧ P s) ↔
      active B R x=B x ∧ ∀ s, B x s → P s := by
    constructor
    · intro h
      refine ⟨funext (fun s => propext ⟨And.left,fun i => ?_⟩),fun s i => ?_⟩
      · obtain ⟨y,j,_⟩ := h s i; exact ⟨i,y,j⟩
      · obtain ⟨_,_,j⟩ := h s i; exact j
    · rintro ⟨e,h⟩ s i
      obtain ⟨y,j⟩ := (show active B R x s by rw [e]; exact i).2
      exact ⟨y,j,h s i⟩
  simp only [l,r]
  exact scenario _ _

theorem conditional (D P : X → Prop) (C : X → Y → Prop) :
    (∀ F : X → Y → Prop,
      ((∀ x, D x → ∃ y, C x y ∧ (P x → F x y)) ↔
       (∀ x, D x → P x → ∃ y, C x y ∧ F x y))) ↔
    ((∀ x, D x → P x → ∃ y, C x y) → ∀ x, D x → ¬P x → ∃ y, C x y) := by
  constructor
  · intro h hc x i _
    obtain ⟨y,j,_⟩ := (h (fun _ _ => True)).mpr
      (fun z u v => by obtain ⟨a,b⟩ := hc z u v; exact ⟨a,b,trivial⟩) x i
    exact ⟨y,j⟩
  · intro h F
    constructor
    · intro f x i j
      obtain ⟨y,k,l⟩ := f x i
      exact ⟨y,k,l j⟩
    · intro f x i
      by_cases p : P x
      · obtain ⟨y,k,l⟩ := f x i p; exact ⟨y,k,fun _ => l⟩
      · obtain ⟨y,k⟩ := h (fun z u v => by
          obtain ⟨a,g,_⟩ := f z u v; exact ⟨a,g⟩) x i p
        exact ⟨y,k,fun j => (p j).elim⟩
theorem planning :
    (∃ F : X → S → Y → Prop,
      (∃ x, ∀ s, B x s → ∀ y, R x s y → F x s y) ∧
      ¬∃ x, ∀ s, B x s → ∃ y, R x s y ∧ F x s y) ↔
    (∀ x, ∃ s, B x s) ∧ ∃ x s, B x s ∧ ¬∃ y, R x s y := by
  constructor
  · rintro ⟨F,⟨x,h⟩,g⟩
    constructor
    · intro u
      apply Classical.byContradiction; intro v
      exact g ⟨u,fun s b => (v ⟨s,b⟩).elim⟩
    · apply Classical.byContradiction; intro v
      apply g; refine ⟨x,fun s hs => ?_⟩
      have : ∃ y, R x s y := Classical.byContradiction (fun a => v ⟨x,s,hs,a⟩)
      obtain ⟨y,hy⟩ := this; exact ⟨y,hy,h s hs y hy⟩
  · rintro ⟨a,x,s,hs,b⟩
    refine ⟨fun u _ _ => u=x,⟨x,fun _ _ _ _ => rfl⟩,?_⟩
    rintro ⟨z,h⟩
    obtain ⟨t,ht⟩ := a z
    obtain ⟨_,_,rfl⟩ := h t ht
    obtain ⟨y,hy,_⟩ := h s hs
    exact b ⟨y,hy⟩

theorem conditioned (p : Prop) (C F : Y → Prop) :
    (∃ y, C y ∧ (p → F y)) ↔ (p → ∃ y, C y ∧ F y) ∧ (¬p → ∃ y, C y) := by
  by_cases h : p <;> simp [h]
end Planning

variable {A : Type}

def Serial (G : Scope A) (n : Nat) := ∀ i, i<n → Ser G i
theorem tailSerial {G : Scope A} {n : Nat} (h : Serial G (n+1)) {x} (hx : G [] x) :
    Serial (down G x) n :=
  fun i hi => (ser_succ G i).mp (h (i+1) (by omega)) _ hx
theorem complete {G : Scope A} {n : Nat} (h : Serial G n) :
    ∃ p, p.length=n ∧ Legal G p := by
  induction n generalizing G with
  | zero => exact ⟨[],rfl,trivial⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := (ser_zero _).mp (h 0 (by omega))
    obtain ⟨p,l,g⟩ := ih (tailSerial h hx)
    exact ⟨x::p,by simp [l],hx,g⟩

theorem reuse (q : List Bool) (P : Target A) (G H : Scope A)
    (g : Serial G q.length) (h : Serial H q.length)
    (e : ∀ p, p.length=q.length → (Legal G p ↔ Legal H p)) :
    Phi G q P ↔ Phi H q P := by
  induction q generalizing G H P with
  | nil => rfl
  | cons u q ih =>
    have l (x) (hx : G [] x) : H [] x := by
      obtain ⟨p,n,k⟩ := complete (tailSerial g hx)
      exact ((e (x::p) (by simp [n])).mp ⟨hx,k⟩).1
    have r (x) (hx : H [] x) : G [] x := by
      obtain ⟨p,n,k⟩ := complete (tailSerial h hx)
      exact ((e (x::p) (by simp [n])).mpr ⟨hx,k⟩).1
    rw [Phi,Phi,show H [] = G [] from funext fun x => propext ⟨r x,l x⟩]
    apply quant_congr
    intro x hx
    apply ih _ _ _ (tailSerial g hx) (tailSerial h (l x hx))
    intro p n; simpa [Legal,hx,l x hx] using e (x::p) (by simp [n])

theorem deletion (u : Bool) (G H : Scope A) (q : List Bool) (P Q : Target A)
    (g : Ser G 0)
    (unused : ∀ x, G [] x → down G x=H ∧ tailP P x=Q) :
    Phi G (u::q) P ↔ Phi H q Q := by
  obtain ⟨x,hx⟩ := (ser_zero G).mp g
  rw [Phi]
  have e (y) (hy : G [] y) : Phi (down G y) q (tailP P y) ↔ Phi H q Q := by
    rw [(unused y hy).1,(unused y hy).2]
  cases u
  · exact ⟨fun ⟨y,i,j⟩ => (e y i).mp j,fun k => ⟨x,hx,(e x hx).mpr k⟩⟩
  · exact ⟨fun k => (e x hx).mp (k x hx),fun k y i => (e y i).mpr k⟩

theorem constant_uniform {A : Type} (G : Scope A) (w : Word) (h : depth w=0)
    (P : Target A) (g : Gap G w P) :
    Gap G w (constP ((sameBit true w).holds G)) := by
  have d := sharpD g
  rw [h] at d
  have g' := gap_of_d d
  rw [W] at g'
  exact g'
end QP

/-! ## Modal -/
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false
variable {A : Type}

def modal (R : Rel A) (w : Word) (b : Bool) (x : A) (P : A → Prop) :=
  play (fun _ : Unit => R) (List.replicate w.length ()) w b x P
def Fails (R : Rel A) (w : Word) (x : A) (P : A → Prop) :=
  modal R w true x P ∧ ¬modal R w false x P
def Valid (R : Rel A) (w : Word) (x : A) := ¬∃ P, Fails R w x P

@[simp] theorem mnil (R : Rel A) (b : Bool) (x : A) (P : A → Prop) :
    modal R [] b x P ↔ P x := Iff.rfl
theorem mcons (R : Rel A) (c : Role) (w : Word) (b : Bool) (x : A) (P : A → Prop) :
    modal R (c::w) b x P ↔ quant (mode b c) (R x) (fun y => modal R w b y P) := by
  simp only [modal,List.length_cons,List.replicate_succ,play]
theorem mm {R : Rel A} {w : Word} {b : Bool} {x : A} {P Q : A → Prop}
    (h : ∀ z, P z → Q z) : modal R w b x P → modal R w b x Q := by
  unfold modal
  rw [← chain_run _ _ _ _ _ _ (List.length_replicate ..),
      ← chain_run _ _ _ _ _ _ (List.length_replicate ..)]
  exact nested_mono (fun p _ _ => h _)

def reach (R : Rel A) : Nat → Rel A
  | 0, x, z => x=z
  | n+1, x, z => ∃ y, reach R n x y ∧ R y z
theorem reach_cons (R : Rel A) (n : Nat) (x z : A) :
    reach R (n+1) x z ↔ ∃ y, R x y ∧ reach R n y z := by
  induction n generalizing z with
  | zero => simp [reach]
  | succ n ih =>
    rw [reach]
    simp only [ih]
    constructor
    · rintro ⟨u,⟨v,h,k⟩,l⟩; exact ⟨v,h,_,k,l⟩
    · rintro ⟨v,h,u,k,l⟩; exact ⟨u,⟨v,h,k⟩,l⟩

-- A side b is tested for truth on the left and falsity on the right.
def sign (b : Bool) (p : Prop) := if b then p else ¬p
def block (b : Bool) (w : Word) := if b then ¬LAlt w else ¬RAlt w
def pureBlock (b : Bool) (w : Word) := ∀ c ∈ w, mode b c = b
def lengthBlock (b : Bool) : Word → Nat
  | [] => 0
  | c::w => if mode b c = b then w.length + 1 else lengthBlock b w

theorem sign_cons (R : Rel A) (c : Role) (w : Word) (b : Bool) (x : A) (P : A → Prop) :
    sign b (modal R (c::w) b x P) ↔
    quant (mode b c == b) (R x) (fun y => sign b (modal R w b y P)) := by
  cases c <;> cases b <;> simp [sign,mcons,quant,mode,Classical.not_forall]

theorem pure_eval (R : Rel A) (w : Word) (b : Bool) (x : A) (P : A → Prop)
    (h : pureBlock b w) :
    sign b (modal R w b x P) ↔ ∀ z, reach R w.length x z → sign b (P z) := by
  induction w generalizing x with
  | nil => simp [reach]
  | cons c w ih =>
    simp [pureBlock] at h
    rw [sign_cons,h.1]
    simp only [quant,beq_self_eq_true,ite_true,List.length_cons,reach_cons,ih _ h.2]
    constructor
    · rintro k z ⟨y,r,t⟩; exact k y r z t
    · exact fun k y r z t => k z ⟨y,r,t⟩

theorem canonical (R : Rel A) (w : Word) (b : Bool) (x : A) (P : A → Prop)
    (h : block b w) (g : sign b (modal R w b x P)) :
    ∃ y, sign b (modal R w b x (fun z => sign b (reach R (lengthBlock b w) y z))) ∧
      ∀ z, reach R (lengthBlock b w) y z → sign b (P z) := by
  induction w generalizing x with
  | nil =>
    refine ⟨x,?_,?_⟩ <;> cases b <;> simp_all [reach,sign,lengthBlock]
  | cons c w ih =>
    by_cases e : mode b c=b
    · have p : pureBlock b (c::w) := by
        intro d hd
        cases b <;> cases c <;> cases d <;>
          simp [block,mode,LAlt,RAlt,sub2] at * <;> grind
      rw [lengthBlock,ite_eq_left e]
      refine ⟨x,(pure_eval _ _ _ _ _ p).mpr ?_,(pure_eval _ _ _ _ _ p).mp g⟩
      intro z hz; cases b <;> simp_all [sign]
    · have h' : block b w := by
        cases b <;> simp [block,LAlt,RAlt,sub2] at * <;> grind
      rw [sign_cons] at g
      simp only [quant,beq_iff_eq,e,ite_false] at g
      obtain ⟨y,r,gy⟩ := g
      obtain ⟨v,k,l⟩ := ih y h' gy
      rw [lengthBlock,ite_eq_right e]
      refine ⟨v,?_,l⟩
      rw [sign_cons]; simp only [quant,beq_iff_eq,e,ite_false]
      exact ⟨y,r,k⟩

theorem easy_alt (R : Rel A) (w : Word) (b : Bool) (x : A) (h : block b w) :
    (∃ P, Fails R w x P) ↔
    ∃ y, Fails R w x (fun z => sign b (reach R (lengthBlock b w) y z)) := by
  refine ⟨?_,fun ⟨_,hy⟩ => ⟨_,hy⟩⟩
  rintro ⟨P,l,r⟩
  cases b
  · obtain ⟨y,g,i⟩ := canonical R w false x P h r
    exact ⟨y,mm (fun z p hz => i z hz p) l,g⟩
  · obtain ⟨y,g,i⟩ := canonical R w true x P h l
    exact ⟨y,g,fun h' => r (mm i h')⟩

theorem easy_constant (R : Rel A) (w : Word) (x : A) (h : ¬Triple w) :
    (∃ P, Fails R w x P) ↔ Fails R w x (fun _ => True) ∨ Fails R w x (fun _ => False) := by
  have e (P) := fits_gap (fun _ : Unit => R) (List.replicate w.length ()) w x P
    (List.length_replicate ..)
  constructor
  · rintro ⟨P,g⟩; exact (constants h ((e P).mp g)).imp ((e _).mpr) ((e _).mpr)
  · rintro (g|g) <;> exact ⟨_,g⟩
end QP

/-! ## Definable -/
namespace QP
open Role Term
set_option autoImplicit false
set_option grind.warning false
variable {A : Type}
abbrev Sentence := FO Unit
def models (R : Rel A) (o : A) (f : Sentence) (a : Nat → A) :=
  f.eval (fun _ => True) (fun _ => R) o a

def Term.lift : Term → Term | point => point | var i => var (i+1)
@[simp] theorem lift_val (o : A) (a : Nat → A) (x : A) (t : Term) :
    t.lift.val o (push a x) = t.val o a := by cases t <;> rfl

def path : Nat → Term → Term → Sentence
  | 0, s, t => .eq s t
  | n+1, s, t => .ex (.and (path n s.lift (.var 0)) (.rel () (.var 0) t.lift))
def polarity (b : Bool) (f : Sentence) := if b then f else .neg f
inductive EndTest where
  | bit (k : Bool)
  | cone (b : Bool) (n : Nat)
def atom : EndTest → Term → Term → Sentence
  | .bit k, _, _ => polarity k (.eq point point)
  | .cone b n, s, t => polarity b (path n s t)
def EndTest.holds (R : Rel A) : EndTest → A → A → Prop
  | .bit k, _ => fun _ => k=true
  | .cone b n, x => fun y => sign b (reach R n x y)
def translate (p : EndTest) (b : Bool) : Word → Term → Term → Sentence
  | [], s, t => atom p s t
  | c::w, s, t => polarity (!mode b c) (.ex (.and (.rel () t.lift (.var 0))
      (polarity (!mode b c) (translate p b w s.lift (.var 0)))))
def gapFO (w : Word) (p : EndTest) : Sentence :=
  .and (translate p true w (.var 0) point) (.neg (translate p false w (.var 0) point))

theorem path_ok (R : Rel A) (o : A) (a : Nat → A) (n : Nat) (s t : Term) :
    models R o (path n s t) a ↔ reach R n (s.val o a) (t.val o a) := by
  unfold models
  induction n generalizing s t a with
  | zero => rfl
  | succ n ih => simp only [path,FO.eval,true_and,ih,lift_val,reach]; rfl
theorem atom_ok (R : Rel A) (o : A) (a : Nat → A) (p : EndTest) (s t : Term) :
    models R o (atom p s t) a ↔ EndTest.holds R p (s.val o a) (t.val o a) := by
  cases p with
  | bit k => cases k <;> simp [atom,models,polarity,FO.eval,EndTest.holds]
  | cone b n =>
    have ih := path_ok R o a n s t
    unfold models at *
    cases b <;> simp [EndTest.holds,atom,sign,polarity,FO.eval,ih]

theorem translate_ok (R : Rel A) (o : A) (a : Nat → A) (p : EndTest) (b : Bool)
    (w : Word) (s t : Term) :
    models R o (translate p b w s t) a ↔
      modal R w b (t.val o a) (EndTest.holds R p (s.val o a)) := by
  unfold models
  induction w generalizing s t a with
  | nil => exact atom_ok R o a p s t
  | cons c w ih =>
    rw [mcons,translate]
    cases mode b c <;> simp [polarity,quant,FO.eval,ih,lift_val]
    <;> rfl

theorem gapFO_ok (R : Rel A) (o : A) (a : Nat → A) (w : Word) (p : EndTest) :
    models R o (gapFO w p) a ↔ Fails R w o (EndTest.holds R p (a 0)) := by
  exact and_congr (translate_ok R o a p true w _ _) (not_congr (translate_ok R o a p false w _ _))

def Enumerated (A : Type) := ∃ l : List A, ∀ x, x ∈ l
def Definable (w : Word) :=
  ∃ f : Sentence, ∀ (A : Type), Enumerated A → ∀ (R : Rel A) (o : A),
    models R o f (fun _ => o) ↔ Valid R w o

theorem positive (w : Word) (h : ¬Hard w) :
    ∃ f : Sentence, ∀ (A : Type) (R : Rel A) (o : A) (a : Nat → A),
      models R o f a ↔ Valid R w o := by
  by_cases h0 : Triple w
  · have hb : ∃ b, block b w := by
      by_cases hl : LAlt w
      · exact ⟨false,fun hr => h ⟨h0,hl,hr⟩⟩
      · exact ⟨true,hl⟩
    obtain ⟨b,hb⟩ := hb
    refine ⟨.neg (.ex (gapFO w (.cone b (lengthBlock b w)))),fun A R o a => ?_⟩
    rw [Valid,easy_alt _ _ b _ hb]
    change (¬∃ y, True ∧ models R o _ (push a y)) ↔ _
    simp only [true_and,gapFO_ok,EndTest.holds,push]
  · refine ⟨.and (.neg (gapFO w (.bit true))) (.neg (gapFO w (.bit false))),
      fun A R o a => ?_⟩
    rw [Valid,easy_constant _ _ _ h0,not_or]
    change (¬models R o (gapFO w (.bit true)) a) ∧ (¬models R o (gapFO w (.bit false)) a) ↔ _
    simp [gapFO_ok,EndTest.holds]

theorem easy_def (w : Word) (h : ¬Hard w) : Definable w := by
  obtain ⟨f,g⟩ := positive w h
  exact ⟨f,fun A _ R x => g A R x _⟩
end QP

/-! ## Reduction -/
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false
variable {A : Type}

def Split (F : Rel A) (p : A → Prop) :=
  (∀ e, ∃ u, F e u ∧ p u) ∧ ¬∃ e, ∀ u, F e u → p u
theorem split_neg (F : Rel A) (p : A → Prop) :
    Split F (fun u => ¬p u) ↔ Split F p := by
  simp [Split,Classical.not_forall,and_comm]

inductive Tag where
  | root | star | edge | hEdge | extra | vertex | copy | delay | dead | out
  deriving DecidableEq,Repr
inductive Stage where
  | idle | start | branch | mid (k : Kind) | last
  deriving DecidableEq,Repr
open Tag Stage
abbrev State (A : Type) := Tag × A
def steps (k : Kind) := [start,branch,mid k,last]
def step (F : Rel A) : Stage → Rel (State A)
  | idle, z, z' => z'=z
  | start, (_,a), (t,b) => (t=star ∧ b=a) ∨ t=edge
  | branch, (star,a), (t,b) => t=hEdge ∨ (t=extra ∧ b=a)
  | branch, (edge,a), (t,b) => t=vertex ∧ F a b
  | mid .second, (hEdge,a), (t,b) => t=delay ∧ b=a
  | mid _, (hEdge,a), (t,b) => t=copy ∧ F a b
  | mid k, (extra,a), (t,b) => k≠.second ∧ t=dead ∧ b=a
  | mid k, (vertex,a), (t,b) => (t=copy ∧ b=a) ∨ (k=.third ∧ t=dead ∧ b=a)
  | last, (copy,a), (t,b) => t=out ∧ b=a
  | last, (delay,a), (t,b) => t=out ∧ F a b
  | _, _, _ => False

@[local simp] theorem pullTag (t : Tag) (p : Tag → A → Prop) :
    (∀ a b, a=t → p a b) ↔ ∀ b, p t b :=
  ⟨fun h b => h t b rfl,by rintro h a b rfl; exact h b⟩
@[local simp] theorem q0false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F start (root,x)) P ↔ P (star,x) ∨ (∃ y, P (edge,y)) := by
  simp [quant,step,Prod.exists,or_and_right,exists_or,and_assoc,exists_and_left]
@[local simp] theorem q0true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F start (root,x)) P ↔ P (star,x) ∧ (∀ y, P (edge,y)) := by
  simp [quant,step,Prod.forall,and_imp,or_imp,forall_and]
@[local simp] theorem q1false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F branch (star,x)) P ↔ (∃ y, P (hEdge,y)) ∨ P (extra,x) := by
  simp [quant,step,Prod.exists,or_and_right,exists_or,and_assoc,exists_and_left]
@[local simp] theorem q1true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F branch (star,x)) P ↔ (∀ y, P (hEdge,y)) ∧ P (extra,x) := by
  simp [quant,step,Prod.forall,and_imp,or_imp,forall_and]
@[local simp] theorem q2false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F branch (edge,x)) P ↔ ∃ y, F x y ∧ P (vertex,y) := by
  simp [quant,step,Prod.exists,and_assoc,exists_and_left]
@[local simp] theorem q2true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F branch (edge,x)) P ↔ ∀ y, F x y → P (vertex,y) := by
  simp [quant,step,Prod.forall,and_imp]
@[local simp] theorem q3false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F (mid .first) (hEdge,x)) P ↔ ∃ y, F x y ∧ P (copy,y) := by
  simp [quant,step,Prod.exists,and_assoc,exists_and_left]
@[local simp] theorem q3true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F (mid .first) (hEdge,x)) P ↔ ∀ y, F x y → P (copy,y) := by
  simp [quant,step,Prod.forall,and_imp]
@[local simp] theorem q4false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F (mid .first) (extra,x)) P ↔ P (dead,x) := by
  simp [quant,step,Prod.exists,and_assoc,exists_and_left]
@[local simp] theorem q4true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F (mid .first) (extra,x)) P ↔ P (dead,x) := by
  simp [quant,step,Prod.forall,and_imp]
@[local simp] theorem q5false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F (mid .first) (vertex,x)) P ↔ P (copy,x) := by
  simp [quant,step,Prod.exists,and_assoc,exists_and_left]
@[local simp] theorem q5true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F (mid .first) (vertex,x)) P ↔ P (copy,x) := by
  simp [quant,step,Prod.forall,and_imp]
@[local simp] theorem q6false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F (mid .second) (hEdge,x)) P ↔ P (delay,x) := by
  simp [quant,step,Prod.exists,and_assoc,exists_and_left]
@[local simp] theorem q6true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F (mid .second) (hEdge,x)) P ↔ P (delay,x) := by
  simp [quant,step,Prod.forall,and_imp]
@[local simp] theorem q7false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F (mid .second) (extra,x)) P ↔ False := by
  simp [quant,step]
@[local simp] theorem q7true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F (mid .second) (extra,x)) P ↔ True := by
  simp [quant,step]
@[local simp] theorem q8false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F (mid .second) (vertex,x)) P ↔ P (copy,x) := by
  simp [quant,step,Prod.exists,and_assoc,exists_and_left]
@[local simp] theorem q8true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F (mid .second) (vertex,x)) P ↔ P (copy,x) := by
  simp [quant,step,Prod.forall,and_imp]
@[local simp] theorem q9false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F (mid .third) (hEdge,x)) P ↔ ∃ y, F x y ∧ P (copy,y) := by
  simp [quant,step,Prod.exists,and_assoc,exists_and_left]
@[local simp] theorem q9true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F (mid .third) (hEdge,x)) P ↔ ∀ y, F x y → P (copy,y) := by
  simp [quant,step,Prod.forall,and_imp]
@[local simp] theorem q10false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F (mid .third) (extra,x)) P ↔ P (dead,x) := by
  simp [quant,step,Prod.exists,and_assoc,exists_and_left]
@[local simp] theorem q10true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F (mid .third) (extra,x)) P ↔ P (dead,x) := by
  simp [quant,step,Prod.forall,and_imp]
@[local simp] theorem q11false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F (mid .third) (vertex,x)) P ↔ P (copy,x) ∨ P (dead,x) := by
  simp [quant,step,Prod.exists,or_and_right,exists_or,and_assoc,exists_and_left]
@[local simp] theorem q11true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F (mid .third) (vertex,x)) P ↔ P (copy,x) ∧ P (dead,x) := by
  simp [quant,step,Prod.forall,and_imp,or_imp,forall_and]
@[local simp] theorem q12false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F last (copy,x)) P ↔ P (out,x) := by
  simp [quant,step,Prod.exists,and_assoc,exists_and_left]
@[local simp] theorem q12true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F last (copy,x)) P ↔ P (out,x) := by
  simp [quant,step,Prod.forall,and_imp]
@[local simp] theorem q13false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F last (delay,x)) P ↔ ∃ y, F x y ∧ P (out,y) := by
  simp [quant,step,Prod.exists,and_assoc,exists_and_left]
@[local simp] theorem q13true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F last (delay,x)) P ↔ ∀ y, F x y → P (out,y) := by
  simp [quant,step,Prod.forall,and_imp]
@[local simp] theorem q14false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F last (dead,x)) P ↔ False := by
  simp [quant,step]
@[local simp] theorem q14true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F last (dead,x)) P ↔ True := by
  simp [quant,step]
theorem reduction (F : Rel A) (o : A) (k : Kind) (P : State A → Prop) :
    Fits (step F) (steps k) (base k) (root,o) P ↔ Split F (fun u => P (out,u)) := by
  cases k <;> simp [Fits,steps,base,play,mode,Split,-not_exists]
  all_goals exact fun h x hx => (h ⟨x,hx⟩).elim

theorem hard_reduction (w : Word) (h : Hard w) :
    ∃ ls : List Stage, ls.length = w.length ∧
    ∀ (A : Type) (F : Rel A) (o : A) (P : State A → Prop),
      Fits (step F) ls w (root,o) P ↔ Split F (fun u => P (out,u)) := by
  obtain ⟨k,d,hw⟩ := (coverage w).mp h
  obtain ⟨ls,hp⟩ := pad idle (steps k) hw (by cases k <;> cases d <;> rfl)
  refine ⟨ls,hp.sizes.1,fun A F o P => ?_⟩
  rw [hp.gap_eq (step F) (by intros; rfl)]
  cases d
  · exact reduction F o k P
  · change Fits _ _ ((base k).map flip) _ _ ↔ _
    rw [fits_dual,reduction]
    exact split_neg F (fun u => P (out,u))

theorem split_reduction (w : Word) (h : Hard w) :
    ∃ ls : List Stage, ls.length = w.length ∧
    ∀ (A : Type) (F : Rel A) (o : A),
      (∃ P, Fits (step F) ls w (root,o) P) ↔ ∃ p, Split F p := by
  obtain ⟨ls,n,u⟩ := hard_reduction w h
  refine ⟨ls,n,fun A F o => ⟨?_,?_⟩⟩
  · rintro ⟨P,g⟩; exact ⟨_,(u A F o P).mp g⟩
  · rintro ⟨p,g⟩; exact ⟨fun z => p z.2,(u A F o _).mpr g⟩
end QP

/-! ## Frames -/
namespace QP
open Tag Stage
set_option autoImplicit false
set_option grind.warning false
variable {A B : Type}

theorem fin_enum (n : Nat) : Enumerated (Fin n) := by
  refine ⟨List.finRange n,fun i => ?_⟩
  exact List.mem_iff_get.mpr ⟨⟨i.val,by simp⟩,by simp⟩
theorem prod_enum (ha : Enumerated A) (hb : Enumerated B) : Enumerated (A × B) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  refine ⟨u.flatMap (fun x => v.map (Prod.mk x)),?_⟩
  rintro ⟨x,y⟩
  exact List.mem_flatMap.mpr ⟨x,hu x,List.mem_map_of_mem (hv y)⟩

abbrev World (ls : List Stage) (A : Type) := Fin (ls.length+1) × State A
def origin (ls : List Stage) (o : A) : World ls A := (⟨0,by omega⟩,root,o)
def frame (ls : List Stage) (F : Rel A) : Rel (World ls A) :=
  fun x y => y.1.val=x.1.val+1 ∧ ∃ l, ls[x.1.val]?=some l ∧ step F l x.2 y.2

theorem frame_enum (ls : List Stage) (n : Nat) : Enumerated (World ls (Fin n)) := by
  refine prod_enum (fin_enum _) (prod_enum ?_ (fin_enum _))
  refine ⟨[root,star,edge,hEdge,extra,vertex,copy,delay,dead,out],?_⟩
  intro t; cases t <;> simp

theorem unroll (ls : List Stage) (F : Rel A) (P : World ls A → Prop) (b : Bool)
    (w : Word) (i : Fin (ls.length+1)) (x : State A) (h : i.val+w.length=ls.length) :
    modal (frame ls F) w b (i,x) P ↔
      play (step F) (ls.drop i.val) w b x (fun y => P (⟨ls.length,by omega⟩,y)) := by
  induction w generalizing i x with
  | nil =>
    simp at h
    have e : i=⟨ls.length,by omega⟩ := Fin.ext h
    rw [e]
    simp [play]
  | cons c w ih =>
    simp only [List.length_cons] at h
    let j : Fin (ls.length+1) := ⟨i.val+1,by omega⟩
    have hj : j.val+w.length=ls.length := by dsimp [j]; omega
    have e : ls.drop i.val = ls[i.val]'(by omega)::ls.drop j.val := by
      rw [List.drop_eq_getElem_cons (by omega)]
    rw [mcons,e,play]
    have eqv (k : Fin (ls.length+1)) (z : State A) :
        frame ls F (i,x) (k,z) ↔ k=j ∧ step F ls[i.val] x z := by
      simp [frame,List.getElem?_eq_getElem (show i.val < ls.length by omega),j,Fin.ext_iff]
    cases mode b c <;> simp [quant,Prod.forall,Prod.exists,eqv,and_imp,and_assoc,ih j _ hj]
    constructor
    · exact fun k a b => (ih j _ hj).mp ∘ k j a b rfl
    · rintro k a s t rfl he; exact (ih j _ hj).mpr (k s t he)

theorem frame_gap (ls : List Stage) (F : Rel A) (o : A) (w : Word) (n : ls.length=w.length) :
    (¬ Valid (frame ls F) w (origin ls o)) ↔ ∃ P, Fits (step F) ls w (root,o) P := by
  simp only [Valid,Classical.not_not]
  have hh (P : World ls A → Prop) (b : Bool) := unroll ls F P b w ⟨0,by omega⟩
    (root,o) (by simp [n])
  simp only [List.drop_zero] at hh
  constructor
  · rintro ⟨P,a,b⟩
    exact ⟨_,(hh P true).mp a,mt (hh P false).mpr b⟩
  · rintro ⟨P,a,b⟩
    exact ⟨fun z => P z.2,(hh _ true).mpr a,mt (hh _ false).mp b⟩

namespace Ring
variable {n : Nat}
def zero (h : 0<n) : Fin n := ⟨0,h⟩
def next (x : Fin n) : Fin n :=
  if h : x.val+1<n then ⟨x.val+1,h⟩ else ⟨0,by omega⟩
def incidence (e u : Fin n) := u=e ∨ u=next e
theorem inc_eq (e u : Fin n) : incidence e u ↔
    u.val=e.val ∨ u.val=e.val+1 ∨ e.val+1=n ∧ u.val=0 := by
  unfold incidence next; split <;> simp only [Fin.ext_iff] <;> omega
theorem colors (p : Fin n → Prop) : Split incidence p ↔
    ∀ i, p (next i) ↔ ¬p i := by
  constructor
  · rintro ⟨h,k⟩ i
    obtain ⟨u,e,a⟩ := h i
    have : ¬(p i ∧ p (next i)) := by
      rintro ⟨b,c⟩; apply k; refine ⟨i,?_⟩; rintro u (rfl|rfl) <;> assumption
    rcases e with rfl|rfl <;> grind
  · intro h
    constructor
    · intro e
      by_cases he : p e
      · exact ⟨e,.inl rfl,he⟩
      · exact ⟨_,.inr rfl,(h e).mpr he⟩
    · rintro ⟨e,k⟩
      exact (h e).mp (k _ (.inr rfl)) (k _ (.inl rfl))

theorem parity (hn : 0<n) : (∃ p : Fin n → Prop, Split incidence p) ↔ n%2=0 := by
  constructor
  · rintro ⟨p,h⟩
    have c := (colors p).mp h
    have alt : ∀ i (hi : i<n), (p ⟨i,hi⟩ ↔ p (zero hn)) ↔ i%2=0 := by
      intro i
      induction i with
      | zero => simp [zero]
      | succ i ih =>
        intro hi
        have h0 : i<n := by omega
        have a := c ⟨i,h0⟩
        simp only [next,dite_eq_left hi] at a
        have b := ih h0
        have : (i+1)%2=0 ↔ ¬i%2=0 := by omega
        grind
    have hl : n-1<n := by omega
    have e := c ⟨n-1,hl⟩
    have k : ¬ n-1+1<n := by omega
    simp only [next,dite_eq_right k] at e
    have b := alt (n-1) hl
    unfold zero at b
    have : ¬(n-1)%2=0 := by grind
    omega
  · intro h
    refine ⟨fun i => i.val%2=0,(colors _).mpr ?_⟩
    intro i; have : i.val<n := i.isLt; unfold next; split <;> simp <;> omega
end Ring
end QP

/-! ## Game -/
/-! A back-and-forth argument with two fixed landmarks. The endpoint n
is a sentinel, not a selectable vertex. -/
namespace QP.Game
set_option autoImplicit false
set_option grind.warning false
variable {n m t : Nat}
def Close (t a b c d : Nat) :=
  (a+t ≤ c ∧ b+t ≤ d) ∨ (c+t ≤ a ∧ d+t ≤ b) ∨ a+d=b+c
structure Good (n m t : Nat) (H : Rel Nat) : Prop where
  zero : H 0 0
  last : H n m
  ok : ∀ {a b c d}, H a b → H c d → Close t a b c d

variable {H : Rel Nat}
theorem Good.flip (h : Good n m t H) : Good m n t (fun a b => H b a) := by
  refine ⟨h.zero,h.last,?_⟩
  intro a b c d i j
  have := h.ok i j; unfold Close at *; omega

theorem largest (p : Nat → Prop) (k : Nat) (h : p 0) :
    ∃ j, j ≤ k ∧ p j ∧ ∀ i, i ≤ k → p i → i ≤ j := by
  induction k with
  | zero => exact ⟨0,Nat.le_refl _,h,fun _ e _ => e⟩
  | succ k ih =>
    by_cases a : p (k+1)
    · exact ⟨_,Nat.le_refl _,a,fun _ e _ => e⟩
    obtain ⟨j,hj,pj,l⟩ := ih
    refine ⟨j,by omega,pj,fun i hi pi => l i ?_ pi⟩
    have : i≠k+1 := by rintro rfl; exact a pi
    omega

theorem reply (h : Good n m (2*t) H) (ht : 0<t) (x : Fin n) :
    ∃ y : Fin m, ∀ a b, H a b → Close t x.val y.val a b := by
  by_cases near : ∃ a b, H a b ∧ a<x.val+t ∧ x.val<a+t
  · obtain ⟨a,b,i,l,r⟩ := near
    have z := h.ok h.zero i
    have e := h.ok h.last i
    unfold Close at z e
    refine ⟨⟨x.val+b-a,by omega⟩,?_⟩
    intro c d j
    have f := h.ok i j
    unfold Close at f ⊢; dsimp; omega
  · have far (a b) (i : H a b) : a+t ≤ x.val ∨ x.val+t ≤ a := by
      apply Classical.byContradiction; intro bad
      exact near ⟨a,b,i,by omega,by omega⟩
    have pos := far 0 0 h.zero
    obtain ⟨a,ha,⟨b,hb⟩,maxi⟩ :=
      largest (fun a => ∃ b, H a b) (x.val-t) ⟨0,h.zero⟩
    have e := h.ok hb h.last
    have last := far n m h.last
    unfold Close at e
    refine ⟨⟨b+t,by omega⟩,?_⟩
    intro c d j
    have f := h.ok hb j
    have k := far c d j
    have l : c ≤ x.val-t → c ≤ a := fun u => maxi c u ⟨d,j⟩
    unfold Close at f ⊢; dsimp; omega

theorem extend (h : Good n m (2*t) H) (ht : 0<t) (x : Fin n) :
    ∃ (y : Fin m) (K : Rel Nat), Good n m t K ∧ K x.val y.val ∧ ∀ a b, H a b → K a b := by
  obtain ⟨y,hxy⟩ := reply h ht x
  refine ⟨y,fun a b => H a b ∨ a=x.val ∧ b=y.val,
    ⟨.inl h.zero,.inl h.last,?_⟩,.inr ⟨rfl,rfl⟩,fun _ _ => Or.inl⟩
  rintro a b c d (i|⟨rfl,rfl⟩) (j|⟨rfl,rfl⟩)
  · have := h.ok i j; unfold Close at *; omega
  · have := hxy _ _ i; unfold Close at *; omega
  · exact hxy _ _ j
  · unfold Close; omega

open Ring Tag
variable {ls : List Stage}
abbrev V (ls : List Stage) (n : Nat) := World ls (Fin n)
def Pair (H : Rel Nat) (x : V ls n) (y : V ls m) :=
  x.1=y.1 ∧ x.2.1=y.2.1 ∧ H x.2.2.val y.2.2.val

theorem atoms (h : Good n m t H) (ht : 2 ≤ t) (a c : Fin n) (b d : Fin m)
    (i : H a.val b.val) (j : H c.val d.val) :
    (a=c ↔ b=d) ∧ (incidence a c ↔ incidence b d) := by
  have z := h.ok j h.zero
  have e := h.ok i h.last
  have f := h.ok i j
  rw [inc_eq,inc_eq,Fin.ext_iff,Fin.ext_iff]
  unfold Close at *; omega

theorem layer (l : Stage) (s u : Tag) (a c : Fin n) (b d : Fin m)
    (e : a=c ↔ b=d) (f : incidence a c ↔ incidence b d) :
    step incidence l (s,a) (u,c) ↔ step incidence l (s,b) (u,d) := by
  have ee : c=a ↔ d=b := by rw [eq_comm,e,eq_comm]
  cases l with
  | mid k => cases k <;> cases s <;> simp [step,f,ee]
  | _ => cases s <;> simp [step,f,ee]

theorem transfer (h : Good n m t H) (ht : 2 ≤ t) {x u : V ls n} {y v : V ls m}
    (i : Pair H x y) (j : Pair H u v) :
    (x=u ↔ y=v) ∧ (frame ls incidence x u ↔ frame ls incidence y v) := by
  rcases x with ⟨l,s,a⟩; rcases u with ⟨k,r,c⟩
  rcases y with ⟨l',s',b⟩; rcases v with ⟨k',r',d⟩
  simp only [Pair] at i j
  rcases i with ⟨rfl,rfl,i⟩; rcases j with ⟨rfl,rfl,j⟩
  obtain ⟨e,f⟩ := atoms h ht a c b d i j
  simp [frame,e,layer _ s r a c b d e f]

def size : Sentence → Nat
  | .eq _ _ | .rel _ _ _ => 0
  | .neg f => size f
  | .and f g => max (size f) (size g)
  | .ex f => 1+size f
def scale (k : Nat) := 2*2^k
theorem stepScale (k : Nat) : scale (k+1) = 2*scale k := by
  unfold scale; rw [Nat.pow_succ]; omega
theorem large (k : Nat) : 2 ≤ scale k := by
  have := Nat.two_pow_pos k; unfold scale; omega

theorem matchVar {a : Nat → V ls n} {b : Nat → V ls m}
    (h : Good n m (2*t) H) (ht : 0<t) (ha : ∀ i, Pair H (a i) (b i))
    (x : V ls n) :
    ∃ (y : V ls m) (K : Rel Nat), Good n m t K ∧
      ∀ i, Pair K (push a x i) (push b y i) := by
  obtain ⟨y,K,g,r,inc⟩ := extend h ht x.2.2
  refine ⟨(x.1,x.2.1,y),K,g,?_⟩
  rintro (_|i)
  · exact ⟨rfl,rfl,r⟩
  · exact ⟨(ha i).1,(ha i).2.1,inc _ _ (ha i).2.2⟩

theorem compareFO (hn : 0<n) (hm : 0<m) (f : Sentence) (k : Nat)
    (a : Nat → V ls n) (b : Nat → V ls m)
    (h : Good n m (scale k) H) (hk : size f ≤ k) (ha : ∀ i, Pair H (a i) (b i)) :
    models (frame ls incidence) (origin ls (zero hn)) f a ↔
    models (frame ls incidence) (origin ls (zero hm)) f b := by
  unfold models
  induction f generalizing k a b H with
  | eq s u | rel _ s u =>
    have he (z : Term) : Pair H (z.val (origin ls (zero hn)) a)
        (z.val (origin ls (zero hm)) b) := by
      cases z
      · apply ha
      · exact ⟨rfl,rfl,h.zero⟩
    first | exact (transfer h (large k) (he s) (he u)).1
          | exact (transfer h (large k) (he s) (he u)).2
  | neg f ih => exact not_congr (ih k a b h hk ha)
  | and f g ih ig =>
    simp [size] at hk
    exact and_congr (ih k a b h (by omega) ha) (ig k a b h (by omega) ha)
  | ex f ih =>
    cases k with
    | zero => simp [size] at hk
    | succ k =>
      rw [stepScale] at h
      have hl := large k
      have le : size f ≤ k := by simp [size] at hk; omega
      simp only [FO.eval,true_and]
      constructor
      · rintro ⟨x,hx⟩
        obtain ⟨y,K,g,p⟩ := matchVar h (by omega) ha x
        exact ⟨y,(ih k _ _ g le p).mp hx⟩
      · rintro ⟨y,hy⟩
        have hh (i) : Pair (fun v u => H u v) (b i) (a i) :=
          ⟨(ha i).1.symm,(ha i).2.1.symm,(ha i).2.2⟩
        obtain ⟨x,K,g,p⟩ := matchVar h.flip (by omega) hh y
        exact ⟨x,(ih k _ _ g.flip le (fun i =>
          ⟨(p i).1.symm,(p i).2.1.symm,(p i).2.2⟩)).mpr hy⟩

theorem initial (u : t≤n) (v : t≤m) :
    Good n m t (fun i j => i=0 ∧ j=0 ∨ i=n ∧ j=m) := by
  refine ⟨.inl ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩,?_⟩
  intro a b c d i j
  unfold Close; omega

theorem negative (w : Word) (hw : Hard w) (defn : Definable w) : False := by
  obtain ⟨f,hf⟩ := defn
  obtain ⟨ls,len,red⟩ := split_reduction w hw
  have law (i : Nat) (hi : 0<i) :
      (¬ models (frame ls incidence) (origin ls (zero hi)) f (fun _ => origin ls (zero hi)))
        ↔ i%2=0 := by
    rw [hf _ (frame_enum ls i),frame_gap ls _ _ w len,red,Ring.parity hi]
  let t := scale (size f)
  have ht : 2≤t := large _
  have hn : 0<2*t := by omega
  have hm : 0<2*t+1 := by omega
  have e := compareFO (ls:=ls) hn hm f (size f) (fun _ => origin ls (zero hn))
    (fun _ => origin ls (zero hm)) (initial (show t≤2*t by omega) (by omega))
    (Nat.le_refl _) (fun _ => ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩)
  have u := (law _ hn).mpr (by omega)
  have v := (law _ hm).mp (mt e.mpr u)
  omega
end QP.Game

namespace QP
theorem finite_boundary (w : Word) : Definable w ↔ ¬Hard w :=
  ⟨fun d h => Game.negative w h d,easy_def w⟩
end QP

/-! ## Tables -/
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false
variable {A B : Type}

/-- A node stores its incoming label. The root label is ignored on nonempty words. -/
inductive Tree (A : Type) where
  | node (val : A) (kids : List (Tree A))
def Tree.val : Tree A → A | .node x _ => x
def Tree.kids : Tree A → List (Tree A) | .node _ ts => ts

def Covers (G : Scope A) : Word → Tree A → Prop
  | [], t => t.kids=[]
  | _::w, t =>
    (∀ x, G [] x ↔ ∃ s ∈ t.kids, s.val=x) ∧
    ∀ s ∈ t.kids, Covers (down G s.val) w s

def foldQ (u : Bool) (ts : List B) (p : B → Bool) :=
  if u then ts.all p else ts.any p
theorem foldQ_ok (u : Bool) (ts : List B) (p : B → Bool) (G : A → Prop)
    (q : A → Prop) (v : B → A) (e : ∀ x, G x ↔ ∃ s ∈ ts, v s=x)
    (h : ∀ s ∈ ts, p s=true ↔ q (v s)) :
    foldQ u ts p=true ↔ quant u G q := by
  cases u <;> simp only [foldQ,quant,ite_true,Bool.false_eq_true,ite_false,
    List.all_eq_true,List.any_eq_true]
  · constructor
    · rintro ⟨s,hs,g⟩; exact ⟨_,(e _).mpr ⟨_,hs,rfl⟩,(h _ hs).mp g⟩
    · rintro ⟨x,g,hx⟩
      obtain ⟨s,hs,rfl⟩ := (e _).mp g; exact ⟨_,hs,(h _ hs).mpr hx⟩
  · constructor
    · intro f x g
      obtain ⟨s,hs,rfl⟩ := (e _).mp g; exact (h _ hs).mp (f _ hs)
    · exact fun f s hs => (h _ hs).mpr (f _ ((e _).mpr ⟨_,hs,rfl⟩))

structure Row where
  tt : Bool
  tf : Bool
  ft : Bool
  ff : Bool
  gap : Bool
def Row.read (d : Row) (b k : Bool) :=
  if b then (if k then d.tt else d.tf) else (if k then d.ft else d.ff)
def Row.top (d : Row) := d.tt && !d.ft
def Row.ok (d : Row) (G : Scope A) (w : Word) (r : Nat) :=
  (∀ b k, d.read b k=true ↔ (closed b k w).holds G) ∧
  (d.gap=true ↔ (D w r).holds G)

abbrev Table (A : Type) := Tree (A × Row)
def stepRow (c : Role) (r : Nat) (ts : List (Table A)) : Row :=
  let f := fun b k => foldQ (mode b c) ts (fun t => t.val.2.read b k)
  let a := f true true
  let b := f true false
  let d := f false true
  let e := f false false
  let any := ts.any (fun t => t.val.2.gap)
  let all := ts.all (fun t => t.val.2.gap)
  let g := if r=0 then (a && !d) || (b && !e) else
    match c with | U => a && any | E => !e && any | C => all
  ⟨a,b,d,e,g⟩
def build : Word → Nat → Tree A → Table A
  | [], _, t => .node (t.val,⟨true,false,true,false,false⟩) []
  | c::w, r, t =>
    let ts := t.kids.map (build w (r-1))
    .node (t.val,stepRow c r ts) ts
def Checked (G : Scope A) (w : Word) (r : Nat) (t : Table A) : Prop :=
  t.val.2.ok G w r ∧ match w with
  | [] => True
  | _::v =>
    (∀ x, G [] x ↔ ∃ s ∈ t.kids, s.val.1=x) ∧
    ∀ s ∈ t.kids, Checked (down G s.val.1) v (r-1) s

theorem Checked.row {G : Scope A} {w : Word} {r : Nat} {t : Table A}
    (h : Checked G w r t) : t.val.2.ok G w r := by rw [Checked.eq_def] at h; exact h.1

theorem row_ok (c : Role) (w : Word) (r : Nat) (G : Scope A) (ts : List (Table A))
    (e : ∀ x, G [] x ↔ ∃ s ∈ ts, s.val.1=x)
    (h : ∀ s ∈ ts, s.val.2.ok (down G s.val.1) w (r-1)) :
    (stepRow c r ts).ok G (c::w) r := by
  have f (b k) : foldQ (mode b c) ts (fun t => t.val.2.read b k)=true ↔
      (closed b k (c::w)).holds G :=
    foldQ_ok _ _ _ _ _ _ e (fun s hs => (h s hs).1 b k)
  have m (u) : foldQ u ts (fun t => t.val.2.gap)=true ↔
      quant u (G []) (fun x => (D w (r-1)).holds (down G x)) :=
    foldQ_ok _ _ _ _ _ _ e (fun s hs => (h s hs).2)
  constructor
  · intro b k; cases b <;> cases k <;> exact f _ _
  · have a := m false
    have b := m true
    simp only [foldQ,Bool.false_eq_true,ite_false,ite_true] at a b
    cases r with
    | zero =>
      simp only [stepRow,ite_true,D,sameBit,Test.holds,Bool.or_eq_true,Bool.and_eq_true,
        Bool.not_eq_true',Bool.eq_false_iff,ne_eq,f]
    | succ r =>
      simp only [Nat.succ_sub_one] at a b
      cases c <;> simp only [stepRow,Nat.succ_ne_zero,ite_false,D,Test.holds,
        Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,f,a,b]

@[simp] theorem build_val (w : Word) (r : Nat) (t : Tree A) : (build w r t).val.1=t.val := by
  cases w <;> rfl
theorem build_ok {w : Word} {G : Scope A} {t : Tree A} (r : Nat) (h : Covers G w t) :
    Checked G w r (build w r t) := by
  induction w generalizing G r t with
  | nil =>
    cases r <;> simp [Checked,build,Tree.val,Row.ok,Row.read,D,Test.holds,sameBit,
      closed] <;> intros <;> split <;> simp
  | cons c w ih =>
    rw [Covers] at h
    have e (x) : G [] x ↔ ∃ s ∈ t.kids.map (build w (r-1)), s.val.1=x := by
      rw [h.1]
      constructor
      · rintro ⟨s,hs,rfl⟩; exact ⟨_,List.mem_map_of_mem hs,build_val ..⟩
      · rintro ⟨_,h',eq⟩
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h'
        exact ⟨s,hs,by rwa [build_val] at eq⟩
    have g (s) (hs : s ∈ t.kids.map (build w (r-1))) :
        Checked (down G s.val.1) w (r-1) s := by
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
      rw [build_val]
      exact ih _ (h.2 u hu)
    rw [Checked]
    exact ⟨row_ok c w r G _ e (fun s hs => (g s hs).row),e,g⟩

def action (c : Role) (d b : Bool) : Bool :=
  match c with | U => !d || b | E => d && b | C => b

-- Two entries suffice for the inherited unary Boolean function.
abbrev Bits := Bool × Bool
def applyBits (p : Bits) (b : Bool) := if b then p.2 else p.1
def pass (p : Bits) (c : Role) (d : Bool) : Bits :=
  (applyBits p (action c d false),applyBits p (action c d true))
theorem compose (p : Bits) (c : Role) (d b : Bool) :
    applyBits (pass p c d) b=applyBits p (action c d b) := by cases b <;> rfl

def mark : Word → Nat → Bits → Table A → Tree (A × Bool)
  | _, 0, p, t => .node (t.val.1,applyBits p t.val.2.top) []
  | [], _+1, p, t => .node (t.val.1,applyBits p false) []
  | c::w, r+1, p, t =>
    .node (t.val.1,false) (t.kids.map (fun s => mark w r (pass p c s.val.2.gap) s))

def Reads (t : Tree (A × Bool)) : List A → Bool → Prop
  | [], b => t.val.2=b
  | x::xs, b => ∃ s ∈ t.kids, s.val.1=x ∧ Reads s xs b
@[simp] theorem mark_val (w : Word) (r : Nat) (p : Bits) (t : Table A) :
    (mark w r p t).val.1=t.val.1 := by cases w <;> cases r <;> rfl

theorem mark_ok {w : Word} {G : Scope A} {t : Table A} (xs : List A)
    (p : Bits) (b : Bool) (h : Checked G w xs.length t) (n : xs.length ≤ w.length) :
    Reads (mark w xs.length p t) xs b ↔
      Legal G xs ∧ ∃ k, (k=true ↔ (W w xs.length).holds G xs) ∧ applyBits p k=b := by
  induction xs generalizing G w t p with
  | nil =>
    have ht : t.val.2.top=true ↔ (W w 0).holds G [] := by
      simp only [Row.top,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
        W,Open.holds,sameBit,Test.holds]
      exact and_congr (h.row.1 true true) (not_congr (h.row.1 false true))
    simp only [Reads,List.length_nil,mark,Tree.val,Legal,true_and,← ht]
    exact ⟨fun e => ⟨_,Iff.rfl,e⟩,fun ⟨k,f,g⟩ => by rwa [Bool.eq_iff_iff.mpr f] at g⟩
  | cons x xs ih =>
    cases w with
    | nil => simp at n
    | cons c w =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at n
      rw [Checked] at h
      have a (s : Table A) (hs : s∈t.kids) (e : s.val.1=x) :
          Checked (down G x) w xs.length s := by rw [←e]; exact h.2.2 _ hs
      have kstep (s : Table A) (hs : s ∈ t.kids) (e : s.val.1=x) (k : Bool)
          (f : k=true ↔ (W w xs.length).holds (down G x) xs) :
          action c s.val.2.gap k=true ↔ (W (c::w) (x::xs).length).holds G (x::xs) := by
        have gap := (a s hs e).row.2
        cases c <;> simp only [List.length_cons,action,W,Open.holds,Bool.or_eq_true,
          Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq] <;> grind
      simp only [Reads,List.length_cons,mark,Tree.kids,List.mem_map,Legal]
      constructor
      · rintro ⟨_,⟨s,hs,rfl⟩,e,he⟩
        rw [mark_val] at e
        obtain ⟨l,k,f,u⟩ := (ih _ (a s hs e) n).mp he
        rw [compose] at u
        exact ⟨⟨(h.2.1 x).mpr ⟨s,hs,e⟩,l⟩,_,kstep s hs e k f,u⟩
      · rintro ⟨⟨gx,l⟩,k,f,u⟩
        obtain ⟨s,hs,e⟩ := (h.2.1 x).mp gx
        refine ⟨_,⟨s,hs,rfl⟩,by rw [mark_val,e],(ih _ (a s hs e) n).mpr ⟨l,?_⟩⟩
        classical
        let z := decide ((W w xs.length).holds (down G x) xs)
        have hz : z=true ↔ (W w xs.length).holds (down G x) xs := by simp [z]
        exact ⟨z,hz,by rw [compose,Bool.eq_iff_iff.mpr ((kstep s hs e z hz).trans f.symm),u]⟩

def nodes : Word → Tree A → Nat
  | [], _ => 1
  | _::w, t => 1+(t.kids.map (nodes w)).sum
def edges : Word → Tree A → Nat
  | [], _ => 0
  | _::w, t => t.kids.length+(t.kids.map (edges w)).sum

-- One charge per local record and per examined child in each pass.
-- Up to six Boolean scans and one map upwards, one map downwards.
def scans : Word → Nat → Tree A → Nat
  | [], _, _ => 2
  | _::w, r, t =>
    (2+7*t.kids.length + (if r=0 then 0 else t.kids.length)) +
    (t.kids.map (scans w (r-1))).sum

theorem overhead (w : Word) (r : Nat) (t : Tree A) :
    scans w r t ≤ 2*nodes w t + 8*edges w t := by
  induction w generalizing r t with
  | nil => simp [scans,nodes,edges]
  | cons c w ih =>
    have k (ts : List (Tree A)) : (ts.map (scans w (r-1))).sum ≤
        2*(ts.map (nodes w)).sum + 8*(ts.map (edges w)).sum := by
      induction ts with
      | nil => simp
      | cons a l hl =>
        simp only [List.map_cons,List.sum_cons]; have := ih (r-1) a; omega
    simp only [nodes,edges,scans]; have := k t.kids; split <;> omega

def solve (w : Word) (r : Nat) (t : Tree A) :=
  let tab := build w r t
  (tab.val.2.gap,mark w r (false,true) tab)

theorem prefix_algorithm {G : Scope A} {w : Word} {t : Tree A} (r : Nat)
    (h : Covers G w t) (n : r ≤ w.length) :
    ((solve w r t).1=true ↔ Can G w r) ∧
    (∀ xs, xs.length=r → (Reads (solve w r t).2 xs true ↔
      Legal G xs ∧ (W w r).holds G xs)) ∧
    ((solve w r t).1=true → Gap G w ((W w r).holds G)) ∧
    scans w r t ≤ 2*nodes w t + 8*edges w t := by
  have a := build_ok r h
  refine ⟨a.row.2.trans (fixed_pair G w r).1.symm,?_,
    fun g => gap_of_d (a.row.2.mp g),overhead w r t⟩
  rintro xs rfl
  rw [solve,mark_ok xs _ _ a n]
  apply and_congr_right
  intro _
  simp [applyBits]
end QP

/-! ## Decision -/
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false
variable {A : Type}

/-- Evaluate one explicit tree with shared bits at equal final labels. -/
def test : Word → Bool → Tree A → (A → Bool) → Bool
  | [], _, t, p => p t.val
  | c::w, b, t, p => foldQ (mode b c) t.kids (fun s => test w b s p)
def separates (w : Word) (t : Tree A) (p : A → Bool) :=
  test w true t p && !test w false t p

theorem sat {G : Scope A} {w : Word} {t : Tree A} (h : Covers G w t)
    (b : Bool) (p : A → Bool) :
    test w b t p=true ↔ run G w b (finalP t.val (fun a => p a=true)) := by
  induction w generalizing G t with
  | nil => rfl
  | cons c w ih =>
    rw [Covers] at h
    rw [test,run_cons]
    apply foldQ_ok _ _ _ _ _ _ h.1
    intro s hs
    have e : tailP (finalP t.val (fun a => p a=true)) s.val =
        finalP s.val (fun a => p a=true) := by funext l; cases l <;> rfl
    rw [e]; exact ih (h.2 s hs)
theorem sep_ok {G : Scope A} {w : Word} {t : Tree A} (h : Covers G w t)
    (p : A → Bool) :
    separates w t p=true ↔ Gap G w (finalP t.val (fun a => p a=true)) := by
  simp only [separates,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,sat h,Gap]

def labels : Word → Tree A → List A
  | [], t => [t.val]
  | _::w, t => t.kids.flatMap (labels w)
def cones (b : Bool) : Word → Tree A → List (List A)
  | [], t => [[t.val]]
  | c::w, t => if mode b c=b then [labels (c::w) t] else t.kids.flatMap (cones b w)

theorem test_side (w : Word) (b : Bool) (t : Tree A) (c : Role) (p : A → Bool) :
    test (c::w) b t p=b ↔
    if mode b c=b then ∀ u∈t.kids, test w b u p=b else ∃ u∈t.kids, test w b u p=b := by
  cases c <;> cases b <;> simp [test,mode,foldQ,List.all_eq_true,List.any_eq_true,
]

theorem pure_labels {b : Bool} {w : Word} (t : Tree A) (p : A → Bool) (h : pureBlock b w) :
    test w b t p=b ↔ ∀ x ∈ labels w t, p x=b := by
  induction w generalizing t with
  | nil => simp [test,labels]
  | cons c w ih =>
    simp [pureBlock] at h
    rw [test_side,ite_eq_left h.1]
    simp only [labels,List.mem_flatMap,ih _ h.2]
    exact ⟨fun f _ ⟨s,j,i⟩ => f s j _ i,fun f s j x i => f x ⟨s,j,i⟩⟩

theorem alternatives {b : Bool} {w : Word} (t : Tree A) (p : A → Bool) (h : block b w) :
    test w b t p=b ↔ ∃ l ∈ cones b w t, ∀ x ∈ l, p x=b := by
  induction w generalizing t with
  | nil => simp [test,cones]
  | cons c w ih =>
    by_cases e : mode b c=b
    · have k : pureBlock b (c::w) := by
        intro d hd
        cases b <;> cases c <;> cases d <;>
          simp [block,mode,LAlt,RAlt,sub2] at * <;> grind
      simp [cones,e,pure_labels t p k]
    · have h' : block b w := by
        cases b <;> simp [block,LAlt,RAlt,sub2] at * <;> grind
      rw [test_side,ite_eq_right e,cones,ite_eq_right e]
      simp only [ih _ h',List.mem_flatMap]
      constructor
      · rintro ⟨s,j,l,i,u⟩; exact ⟨l,⟨s,j,i⟩,u⟩
      · rintro ⟨l,⟨s,j,i⟩,u⟩; exact ⟨s,j,l,i,u⟩

theorem tmono {b : Bool} {w : Word} {t : Tree A} {p q : A → Bool}
    (h : ∀ x ∈ labels w t, p x=b → q x=b) (g : test w b t p=b) : test w b t q=b := by
  induction w generalizing t with
  | nil => exact h t.val (by simp [labels]) g
  | cons c w ih =>
    have aux (s) (hs : s∈t.kids) :=
      ih (t:=s) (fun x hx => h x (List.mem_flatMap.mpr ⟨s,hs,hx⟩))
    rw [test_side] at g ⊢
    split <;> rename_i h' <;> simp only [h',ite_true,ite_false] at g
    · exact fun s hs => aux s hs (g s hs)
    · obtain ⟨s,j,i⟩ := g; exact ⟨s,j,aux s j i⟩

theorem sep_side (w : Word) (t : Tree A) (p : A → Bool) (b : Bool) :
    separates w t p=true ↔ test w b t p=b ∧ test w (!b) t p=(!b) := by
  cases b <;> simp [separates,and_comm]

variable [DecidableEq A]
def candidate (b : Bool) (l : List A) (x : A) := if x∈l then b else !b
def scan (w : Word) (t : Tree A) (b : Bool) :=
  (cones b w t).any (fun l => separates w t (candidate b l))
theorem scan_ok {w : Word} (t : Tree A) (b : Bool) (h : block b w) :
    scan w t b=true ↔ ∃ p, separates w t p=true := by
  rw [scan,List.any_eq_true]
  constructor
  · rintro ⟨_,_,g⟩; exact ⟨_,g⟩
  · rintro ⟨p,g⟩
    obtain ⟨u,v⟩ := (sep_side w t p b).mp g
    obtain ⟨l,j,k⟩ := (alternatives t p h).mp u
    refine ⟨l,j,(sep_side _ _ _ b).mpr ⟨(alternatives _ _ h).mpr ⟨l,j,?_⟩,tmono ?_ v⟩⟩
    · intro x hx; simp [candidate,hx]
    · intro x _ hx
      unfold candidate; split
      · rename_i i; have := k x i; grind
      · rfl

def checkEasy (w : Word) (t : Tree A) :=
  if Triple w then (scan w t true || scan w t false)
  else separates w t (fun _ => true) || separates w t (fun _ => false)

theorem easy_decision {G : Scope A} {w : Word} {t : Tree A} (hc : Covers G w t)
    (h : ¬Hard w) : checkEasy w t=true ↔ ∃ p, separates w t p=true := by
  rw [checkEasy]; split
  · rename_i u
    rw [Bool.or_eq_true]
    constructor
    · rintro (l|l) <;> rw [scan,List.any_eq_true] at l <;>
        obtain ⟨_,_,g⟩ := l <;> exact ⟨_,g⟩
    · intro g
      by_cases hl : LAlt w
      · exact .inr ((scan_ok t false (fun hr => h ⟨u,hl,hr⟩)).mpr g)
      · exact .inl ((scan_ok t true hl).mpr g)
  · rename_i u
    rw [Bool.or_eq_true]
    constructor
    · rintro (l|l) <;> exact ⟨_,l⟩
    · rintro ⟨p,g⟩
      simp only [sep_ok hc,Bool.false_eq_true] at *
      exact constants u g

theorem bounded {B : Type} {f g : B → Nat} (ts : List B)
    (h : ∀ t, f t ≤ g t) : (ts.map f).sum ≤ (ts.map g).sum := by
  induction ts with
  | nil => simp
  | cons a ts ih => simp only [List.map_cons,List.sum_cons]; exact Nat.add_le_add (h a) ih

theorem below_sum {B : Type} (f : B → Nat) {x : B} {ts : List B} (hx : x∈ts) :
    f x ≤ (ts.map f).sum := by
  induction ts with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|i
    · omega
    · have := ih i; omega

omit [DecidableEq A] in
theorem label_bound (w : Word) (t : Tree A) : (labels w t).length ≤ nodes w t := by
  induction w generalizing t with
  | nil => simp [labels,nodes]
  | cons c w ih =>
    rw [labels,nodes,List.length_flatMap]
    exact Nat.le_trans (bounded _ ih) (by omega)
omit [DecidableEq A] in
theorem cone_bounds (b : Bool) (w : Word) (t : Tree A) :
    (cones b w t).length ≤ nodes w t ∧ ∀ l ∈ cones b w t, l.length ≤ nodes w t := by
  induction w generalizing t with
  | nil => simp [cones,nodes]
  | cons c w ih =>
    rw [cones]; split
    · simp only [List.length_cons,List.length_nil,List.mem_singleton]
      exact ⟨by rw [nodes]; omega,by rintro _ rfl; exact label_bound _ _⟩
    · rw [List.length_flatMap,nodes]
      refine ⟨Nat.le_trans (bounded _ (fun u => (ih u).1)) (by omega),?_⟩
      intro l hl
      obtain ⟨s,j,i⟩ := List.mem_flatMap.mp hl
      have := below_sum (nodes w) j
      have := (ih s).2 _ i
      omega

def certificate (w : Word) (t : Tree A) (l : List A) := separates w t (candidate true l)
theorem certifies (w : Word) (t : Tree A) :
    (∃ p, separates w t p=true) ↔
    ∃ l : List A, l.length ≤ nodes w t ∧ certificate w t l=true := by
  refine ⟨?_,fun ⟨_,_,g⟩ => ⟨_,g⟩⟩
  rintro ⟨p,h⟩
  let l := (labels w t).filter p
  have e (x) (i : x ∈ labels w t) : candidate true l x = p x := by
    cases g : p x <;> simp [candidate,l,i,g]
  refine ⟨l,Nat.le_trans (List.length_filter_le ..) (label_bound _ _),?_⟩
  rw [certificate,sep_side _ _ _ true]
  rw [sep_side _ _ _ true] at h
  exact ⟨tmono (fun x i => by rw [e x i]; exact id) h.1,
    tmono (fun x i => by rw [e x i]; exact id) h.2⟩

-- Charge a full traversal of both sides and a list search of length at
-- most N even at internal nodes. A traversal uses one node visit per
-- record and edge traversal charges included in the constant per record.
def verifyCost (n : Nat) := 2*n*(1+n)
def scanCost (w : Word) (t : Tree A) :=
  let n := nodes w t
  2*n*(1+n) + ((cones true w t).length+(cones false w t).length+2)*verifyCost n

omit [DecidableEq A] in
theorem polynomial (w : Word) (t : Tree A) :
    scanCost w t ≤ (2*nodes w t+3)*verifyCost (nodes w t) := by
  have l := (cone_bounds true w t).1
  have r := (cone_bounds false w t).1
  unfold scanCost
  let n := nodes w t
  have h := Nat.mul_le_mul_right (verifyCost n)
    (show (cones true w t).length+(cones false w t).length+2 ≤ 2*n+2 by unfold n; omega)
  change verifyCost n + _ ≤ (2*n+2+1)*verifyCost n
  rw [Nat.succ_mul (2*n+2),Nat.add_comm]
  exact Nat.add_le_add_right h _

omit [DecidableEq A] in
theorem final_value {G : Scope A} {w : Word} {t : Tree A} (hc : Covers G w t) :
    (∃ P : A → Prop, Gap G w (finalP t.val P)) ↔ ∃ p, separates w t p=true := by
  constructor
  · classical
    rintro ⟨P,g⟩
    refine ⟨fun x => decide (P x),(sep_ok hc _).mpr ?_⟩
    simpa using g
  · rintro ⟨p,g⟩; exact ⟨_,(sep_ok hc _).mp g⟩
end QP

/-! ## Gadget -/
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false
variable {A B : Type}

def Proper : Word → Tree A → Prop
  | [], t => t.kids=[]
  | _::w, t => (t.kids.map Tree.val).Nodup ∧ ∀ u∈t.kids, Proper w u
def treeScope (t : Tree A) : Scope A
  | [], x => ∃ s∈t.kids, s.val=x
  | y::ys, x => ∃ s∈t.kids, s.val=y ∧ treeScope s ys x

theorem unique_child (ts : List (Tree A)) (h : (ts.map Tree.val).Nodup)
    {s u : Tree A} (a : s∈ts) (b : u∈ts) (e : s.val=u.val) : s=u := by
  induction ts with
  | nil => simp at a
  | cons v ts ih =>
    simp only [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp a with rfl|aa <;> rcases List.mem_cons.mp b with rfl|bb
    · rfl
    · exact (h.1 (List.mem_map.mpr ⟨_,bb,e.symm⟩)).elim
    · exact (h.1 (List.mem_map.mpr ⟨_,aa,e⟩)).elim
    · exact ih h.2 aa bb

theorem covered {w : Word} {t : Tree A} (h : Proper w t) : Covers (treeScope t) w t := by
  induction w generalizing t with
  | nil => exact h
  | cons c w ih =>
    rw [Proper] at h
    rw [Covers]
    refine ⟨fun x => by rw [treeScope],fun s hs => ?_⟩
    have e : down (treeScope t) s.val=treeScope s := by
      funext p x; rw [down,treeScope]
      apply propext
      constructor
      · rintro ⟨u,hu,k,hx⟩; rwa [unique_child _ h.1 hu hs k] at hx
      · exact fun a => ⟨s,hs,rfl,a⟩
    rw [e]; exact ih (h.2 s hs)

def deadEnds : Word → Tree A → Nat
  | [], _ => 0
  | _::w, t => if t.kids.isEmpty then 1 else (t.kids.map (deadEnds w)).sum

theorem map_inj {f : A → B} (inj : ∀ x y, f x=f y → x=y)
    {l : List A} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2⟩
    intro i; obtain ⟨y,j,e⟩ := List.mem_map.mp i; exact h.1 (inj y x e ▸ j)

namespace Gadget
inductive Label (A : Type) where
  | blank
  | star
  | edge (e : List A)
  | pt (u : A)
  deriving DecidableEq
open Tree Label
abbrev T (A : Type) := Tree (Label A)

def leaf (x : A) : T A := node (pt x) []
def forced (x : A) : T A := node (pt x) [leaf x]
def distinguished (k : Kind) (e : List A) : T A :=
  node (edge e) (if k=.second then [node blank (e.map leaf)] else e.map forced)
def direct (k : Kind) (x : A) : T A :=
  node (pt x) (if k=.third then [forced x,node blank []] else [forced x])
def edgeNode (k : Kind) (e : List A) : T A := node (edge e) (e.map (direct k))
def extra (k : Kind) : T A := node blank (if k=.second then [] else [node blank []])
def gadget (k : Kind) (F : List (List A)) : T A :=
  node blank (node star (extra k :: F.map (distinguished k)) :: F.map (edgeNode k))

def Well (F : List (List A)) :=
  F≠[] ∧ F.Nodup ∧ ∀ e∈F, e≠[] ∧ e.Nodup

theorem proper (k : Kind) (F : List (List A)) (h : Well F) :
    Proper (base k) (gadget k F) := by
  have l : (F.map (@edge A)).Nodup := map_inj (by simp) h.2.1
  have u (e) (he : e∈F) : (e.map (@pt A)).Nodup := map_inj (by simp) (h.2.2 e he).2
  cases k <;> simp [Proper,base,gadget,direct,edgeNode,forced,leaf,distinguished,extra,
    kids,val,List.map_map,Function.comp_def,List.nodup_cons,l] <;> exact u

def Splits (F : List (List A)) (P : A → Bool) :=
  (∀ e ∈ F, ∃ u∈e, P u=true) ∧ ¬∃ e∈F, ∀ u∈e, P u=true
theorem realizes (k : Kind) (F : List (List A)) (p : Label A → Bool) :
    separates (base k) (gadget k F) p=true ↔ Splits F (fun u => p (pt u)) := by
  cases k <;> simp [separates,test,mode,foldQ,base,gadget,direct,edgeNode,forced,leaf,
    distinguished,extra,kids,val,List.any_map,List.all_map,Function.comp_def,Splits,
    Classical.not_forall]
  all_goals
    intro h x i e
    obtain ⟨u,j,a⟩ := h x i; have := e u j; grind

theorem base_split (k : Kind) (F : List (List A)) :
    (∃ P, separates (base k) (gadget k F) P=true) ↔ ∃ p, Splits F p := by
  constructor
  · rintro ⟨P,h⟩; exact ⟨_,(realizes k F P).mp h⟩
  · rintro ⟨p,h⟩
    exact ⟨fun l => match l with | pt u => p u | _ => false,(realizes k F _).mpr h⟩

theorem sum_constant (l : List A) (n : Nat) :
    (l.map (fun _ => n)).sum=l.length*n := by
  induction l <;> simp_all [Nat.succ_mul,Nat.add_comm]

theorem zero_total (l : List A) (f : A → Nat) (h : ∀ a∈l, f a=0) :
    (l.map f).sum=0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    simp [h.1,ih h.2]

theorem one_dead (F : List (List A)) (h : Well F) :
    deadEnds (base .first) (gadget .first F)=1 := by
  simp [deadEnds,base,gadget,distinguished,extra,kids,edgeNode,direct,forced,leaf,
    List.map_map,Function.comp_def,sum_constant]

  have j :
      (F.map (fun x => if x = [] then 1 else 0)).sum=0 := by
    apply zero_total; intro e i; have := (h.2.2 e i).1
    cases e <;> simp_all
  rw [j]

def input (F : List (List A)) := 1+F.length+(F.map List.length).sum
theorem linear (k : Kind) (F : List (List A)) :
    nodes (base k) (gadget k F) ≤ 6*input F := by
  cases k <;> simp [nodes,base,gadget,distinguished,extra,kids,edgeNode,direct,forced,
    leaf,List.map_map,Function.comp_def,sum_constant,input]
  all_goals induction F <;> simp only [List.length_cons,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,List.length_nil] at * <;> omega
end Gadget
end QP

/-! ## Classification -/
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false
variable {A : Type}

theorem dual_test (w : Word) (b : Bool) (t : Tree A) (P : A → Bool) :
    test (w.map flip) b t P = !test w (!b) t (fun x => !P x) := by
  induction w generalizing t with
  | nil => simp [test]
  | cons c w ih =>
    apply Bool.eq_iff_iff.mpr
    cases c <;> cases b <;> simp [test,mode,foldQ,flip,ih]

def Bad (w : Word) (t : Tree A) := ∃ P, separates w t P=true
theorem dual_bad (w : Word) (t : Tree A) : Bad (w.map flip) t ↔ Bad w t := by
  have u (P : A → Bool) :
      separates (w.map flip) t P=separates w t (fun x => !P x) := by
    simp [separates,dual_test,Bool.and_comm]
  constructor
  · rintro ⟨P,i⟩; exact ⟨_,by rwa [u] at i⟩
  · rintro ⟨P,i⟩; exact ⟨fun x => !P x,by simpa [u] using i⟩
theorem dual_proper (w : Word) (t : Tree A) : Proper (w.map flip) t ↔ Proper w t := by
  induction w generalizing t <;> simp_all [Proper]
theorem dual_nodes (w : Word) (t : Tree A) : nodes (w.map flip) t=nodes w t := by
  induction w generalizing t with
  | nil => rfl
  | cons c w ih => simp [nodes,funext ih]

-- A finite recipe chosen once per fixed word. No input hypergraph
-- participates in finding the subsequence.
inductive Plan where
  | done
  | keep (c : Role) (p : Plan)
  | skip (c : Role) (p : Plan)
namespace Plan
def src : Plan → Word | done => [] | keep c p => c::p.src | skip _ p => p.src
def dst : Plan → Word | done => [] | keep c p | skip c p => c::p.dst
def insert : Plan → Tree A → Tree A
  | done, t => t
  | keep _ p, t => .node t.val (t.kids.map p.insert)
  | skip _ p, t => .node t.val [p.insert t]

theorem exists_plan {s w : Word} (i : s.Sublist w) :
    ∃ p : Plan, p.src=s ∧ p.dst=w := by
  induction i with
  | slnil => exact ⟨done,rfl,rfl⟩
  | cons c i ih =>
    obtain ⟨p,rfl,rfl⟩ := ih; exact ⟨skip c p,rfl,rfl⟩
  | cons_cons c i ih =>
    obtain ⟨p,rfl,rfl⟩ := ih; exact ⟨keep c p,rfl,rfl⟩

@[simp] theorem same_val (p : Plan) (t : Tree A) : (p.insert t).val=t.val := by cases p <;> rfl
theorem proper (p : Plan) (t : Tree A) (h : Proper p.src t) : Proper p.dst (p.insert t) := by
  induction p generalizing t with
  | done => exact h
  | keep c p ih =>
    simp only [src,Proper] at h
    simp [dst,insert,Tree.kids,Proper,List.map_map,Function.comp_def]
    exact ⟨h.1,fun u hu => ih u (h.2 u hu)⟩
  | skip c p ih => simp [dst,insert,Tree.kids,Proper,ih t h]

theorem preserves (p : Plan) (t : Tree A) (b : Bool) (P : A → Bool) :
    test p.dst b (p.insert t) P=test p.src b t P := by
  induction p generalizing t with
  | done => rfl
  | keep c p ih =>
    cases h : mode b c <;> simp [dst,src,insert,test,foldQ,h,Tree.kids,ih,
      List.all_map,List.any_map,Function.comp_def]
  | skip c p ih => cases h : mode b c <;> simp [src,dst,insert,test,foldQ,h,Tree.kids,ih]
theorem bad (p : Plan) (t : Tree A) : Bad p.dst (p.insert t) ↔ Bad p.src t := by
  simp only [Bad,separates,preserves]

theorem linear (p : Plan) (t : Tree A) :
    nodes p.dst (p.insert t) ≤ (p.dst.length+1)*nodes p.src t := by
  induction p generalizing t with
  | done => simp [insert,src,dst]
  | skip c p ih =>
    have h : 1 ≤ nodes p.src t := by cases p.src <;> simp [nodes]
    simp [insert,dst,src,nodes,Tree.kids,Nat.succ_mul]
    have := ih t; rw [Nat.succ_mul] at this; omega
  | keep c p ih =>
    have sum (ts : List (Tree A)) :
        ((ts.map p.insert).map (nodes p.dst)).sum ≤
        (p.dst.length+1)*(ts.map (nodes p.src)).sum := by
      induction ts with
      | nil => simp
      | cons a ts ht =>
        simp only [List.map_cons,List.sum_cons,Nat.mul_add]
        exact Nat.add_le_add (ih a) ht
    cases t with | node a ts =>
      simp only [src,dst,insert,nodes,Tree.kids,List.length_cons]
      rw [Nat.mul_add,Nat.mul_one,Nat.succ_mul (p.dst.length+1)]
      have := sum ts; omega
end Plan

open Gadget
theorem hard_tree (w : Word) (hw : Hard w) :
    ∃ (k : Kind) (p : Plan), ∀ (A : Type) (F : List (List A)), Well F →
    let t := p.insert (gadget k F)
    Proper w t ∧ nodes w t ≤ (w.length+1)*(6*input F) ∧
      (Bad w t ↔ ∃ bit, Splits F bit) := by
  obtain ⟨k,d,sub⟩ := (coverage w).mp hw
  obtain ⟨p,s,v⟩ := Plan.exists_plan sub
  subst w
  refine ⟨k,p,fun A F h => ?_⟩
  dsimp only
  refine ⟨p.proper _ ?_,Nat.le_trans (p.linear _) (Nat.mul_le_mul_left _ ?_),?_⟩
  · rw [s]; cases d <;> simp only [pattern,ite_true,Bool.false_eq_true,ite_false,dual_proper]
      <;> exact proper k F h
  · rw [s]; cases d <;> simp only [pattern,ite_true,Bool.false_eq_true,ite_false,dual_nodes]
      <;> exact linear k F
  · rw [p.bad,s]; cases d <;> simp only [pattern,ite_true,Bool.false_eq_true,ite_false,dual_bad]
      <;> exact base_split k F
end QP

/-! ## Cost -/

/- A costed evaluator for the unit-cost model of Section 6. A node id, a
   child-list pointer, a remaining depth, a word pointer and a label fit in
   one word each. The fixed records (a row, a pair of bits) have constant size.
   Each nonrecursive transition below is one unit, including its bounded
   field accesses, arithmetic, branches and record construction. The total
   counter is instrumentation. No operation on an unbounded list is atomic. -/
namespace QP.Cost
open QP.Role
set_option autoImplicit false
variable {A B : Type}

structure Run (A : Type) where
  val : A
  ticks : Nat

/-- Invoke the callback once per child. Include the empty-list test. -/
def collect (f : A → Run B) : List A → Run (List B)
  | [] => ⟨[],1⟩
  | x::xs =>
    let a := f x
    let b := collect f xs
    ⟨a.val::b.val,1+a.ticks+b.ticks⟩

theorem mapped (xs : List A) (f : A → Run B) (g : A → B) (h : ∀ x, (f x).val=g x) :
    (collect f xs).val=xs.map g := by
  induction xs <;> simp_all [collect]

theorem paid (xs : List A) (f : A → Run B) (k : Nat) (n e : A → Nat)
    (h : ∀ x, (f x).ticks ≤ k*(n x + e x)) :
    (collect f xs).ticks ≤ 1+xs.length+k*((xs.map n).sum+(xs.map e).sum) := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    have t := h x
    simp only [collect,List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega

/-- Each scan reads one fixed Boolean field per child. -/
inductive Field where
  | bit (b k : Bool)
  | gap

def Field.get (f : Field) (t : Table A) := match f with
  | .bit b k => t.val.2.read b k
  | .gap => t.val.2.gap

def scan (u : Bool) (f : Field) : List (Table A) → Run Bool
  | [] => ⟨u,1⟩
  | t::ts =>
    let z := scan u f ts
    let b := f.get t
    ⟨if u then b && z.val else b || z.val, 1+z.ticks⟩

theorem scan_eq (u : Bool) (f : Field) (ts : List (Table A)) :
    scan u f ts=⟨foldQ u ts f.get,ts.length+1⟩ := by
  induction ts with
  | nil => cases u <;> rfl
  | cons t ts ih => rw [scan, ih]; cases u <;> simp [foldQ,Nat.add_comm]

def row (c : Role) (r : Nat) (ts : List (Table A)) : Run Row :=
  let a := scan (mode true c) (.bit true true) ts
  let b := scan (mode true c) (.bit true false) ts
  let d := scan (mode false c) (.bit false true) ts
  let e := scan (mode false c) (.bit false false) ts
  let someGap := scan false .gap ts
  let everyGap := scan true .gap ts
  let g := if r=0 then (a.val && !d.val) || (b.val && !e.val) else
    match c with
    | U => a.val && someGap.val
    | E => !e.val && someGap.val
    | C => everyGap.val
  ⟨⟨a.val,b.val,d.val,e.val,g⟩,
    1+a.ticks+b.ticks+d.ticks+e.ticks+someGap.ticks+everyGap.ticks⟩

theorem row_eq (c : Role) (r : Nat) (ts : List (Table A)) :
    row c r ts = ⟨stepRow c r ts,7+6*ts.length⟩ := by
  simp only [row,scan_eq]
  congr 1
  omega

def up : Word → Nat → Tree A → Run (Table A)
  | [], _, t => ⟨.node (t.val,⟨true,false,true,false,false⟩) [],1⟩
  | c::w, r, t =>
    let ts := collect (up w (r-1)) t.kids
    let z := row c r ts.val
    ⟨.node (t.val,z.val) ts.val, 1+ts.ticks+z.ticks⟩

def downPass : Word → Nat → Bits → Table A → Run (Tree (A × Bool))
  | _, 0, p, t => ⟨.node (t.val.1,applyBits p t.val.2.top) [],1⟩
  | [], _+1, p, t => ⟨.node (t.val.1,applyBits p false) [],1⟩
  | c::w, r+1, p, t =>
    let ts := collect (fun s => downPass w r (pass p c s.val.2.gap) s) t.kids
    ⟨.node (t.val.1,false) ts.val,1+ts.ticks⟩

def algorithm (w : Word) (r : Nat) (t : Tree A) : Run (Bool × Tree (A × Bool)) :=
  let z := up w r t
  let y := downPass w r (false,true) z.val
  ⟨(z.val.val.2.gap,y.val),1+z.ticks+y.ticks⟩

theorem up_spec (w : Word) (r : Nat) (t : Tree A) :
    (up w r t).val=build w r t ∧ (up w r t).ticks ≤ 9*(nodes w t+edges w t) := by
  induction w generalizing r t with
  | nil => simp [up,build,nodes,edges]
  | cons c w ih =>
    have v := mapped t.kids (up w (r-1)) (build w (r-1)) (fun x => (ih _ x).1)
    have b := paid t.kids (up w (r-1)) 9 (nodes w) (edges w) (fun x => (ih _ x).2)
    simp only [up,build,v,row_eq,List.length_map,nodes,edges]
    exact ⟨True.intro,by omega⟩

theorem down_spec (w : Word) (r : Nat) (p : Bits) (t : Table A) :
    (downPass w r p t).val=mark w r p t ∧ (downPass w r p t).ticks ≤ 2*(nodes w t+edges w t) := by
  induction w generalizing r p t with
  | nil => cases r <;> simp [downPass,mark,nodes,edges]
  | cons c w ih =>
    cases r with
    | zero => simp [downPass,mark,nodes,edges]; omega
    | succ r =>
      let f := fun s : Table A => downPass w r (pass p c s.val.2.gap) s
      let g := fun s : Table A => mark w r (pass p c s.val.2.gap) s
      have v := mapped t.kids f g (fun x => (ih _ _ x).1)
      have b := paid t.kids f 2 (nodes w) (edges w) (fun x => (ih _ _ x).2)
      simp only [downPass,mark,nodes,edges]
      exact ⟨congrArg (Tree.node (t.val.1,false)) v, by dsimp [f] at b; omega⟩

theorem shape (w : Word) (r : Nat) (t : Tree A) :
    nodes w (build w r t)=nodes w t ∧ edges w (build w r t)=edges w t := by
  induction w generalizing r t with
  | nil => simp [nodes,edges]
  | cons c w ih =>
    have n : nodes w ∘ build (A:=A) w (r-1) = nodes w := funext fun x => (ih _ x).1
    have e : edges w ∘ build (A:=A) w (r-1) = edges w := funext fun x => (ih _ x).2
    simp only [build,nodes,edges,Tree.kids,List.length_map,List.map_map,n,e,and_self]

def inputSize (w : Word) (t : Tree A) := w.length+nodes w t+edges w t

theorem solve_cost (w : Word) (r : Nat) (t : Tree A) :
    (algorithm w r t).val=solve w r t ∧ (algorithm w r t).ticks ≤ 12*inputSize w t := by
  obtain ⟨u,z⟩ := up_spec w r t
  obtain ⟨d,s⟩ := down_spec w r (false,true) (build w r t)
  rw [(shape w r t).1,(shape w r t).2] at s
  have n : 0 < nodes w t := by cases w <;> simp [nodes] <;> omega
  simp only [algorithm,solve,u,d,inputSize]
  exact ⟨True.intro,by omega⟩

/-- A true first bit reports a counterexample. At the cutoff the marked tree
    contains the separating set, represented by prefix nodes. -/
theorem linear_witness {G : Scope A} {w : Word} {t : Tree A} (r : Nat)
    (h : Covers G w t) (hr : r ≤ w.length) :
    let z := algorithm w r t
    z.ticks ≤ 12*inputSize w t ∧
    (z.val.1=true ↔ Can G w r) ∧
    (∀ xs, xs.length=r → (Reads z.val.2 xs true ↔ Legal G xs ∧ (W w r).holds G xs)) ∧
    (z.val.1=true → Gap G w ((W w r).holds G)) := by
  obtain ⟨v,s⟩ := solve_cost w r t
  obtain ⟨b,j,k,_⟩ := prefix_algorithm r h hr
  dsimp only
  rw [v]
  exact ⟨s,b,j,k⟩

theorem prefixLegal (r : Nat) {G : Scope A} {xs : List A} (h : Legal G xs) :
    Legal G (xs.take r) := by
  induction r generalizing G xs with
  | zero => simp [Legal]
  | succ r ih =>
    cases xs with
    | nil => exact h
    | cons x xs => exact ⟨h.1,ih h.2⟩

/-- Read a counterexample directly from the returned tree, independent of W. -/
theorem returned {G : Scope A} {w : Word} {t : Tree A} (r : Nat)
    (h : Covers G w t) (hr : r ≤ w.length) :
    let z := algorithm w r t
    z.ticks ≤ 12*inputSize w t ∧ (z.val.1=true ↔ Can G w r) ∧
    (z.val.1=true ↔ Gap G w (fun xs => Reads z.val.2 (xs.take r) true)) := by
  obtain ⟨s,b,j,k⟩ := linear_witness r h hr
  refine ⟨s,b,fun p => ?_,fun g => b.mpr ⟨fun ys => Reads (algorithm w r t).val.2 ys true,g⟩⟩
  have f (v : Bool) : run G w v (fun xs => Reads (algorithm w r t).val.2 (xs.take r) true)
      ↔ run G w v ((W w r).holds G) := by
    apply run_congr
    intro xs m a
    rw [j _ (by simp [m,hr]),and_iff_right (prefixLegal r a)]
    exact (W w r).take G xs r (width_bound w r)
  exact ⟨(f true).mpr (k p).1,mt (f false).mp (k p).2⟩
end QP.Cost


/-! ## WordMachine -/

/-! A deterministic word machine. The heap stores single words. It is addressed
by natural numbers and grows at its right end. The only operations on an
identifier are loading, copying and storing. Natural counters support the
zero test and saturating predecessor. The ALU takes only finite tags.
A pair occupies two consecutive addresses. A pointer is its first address.
Code is read-only. The operand stack is empty at every block boundary. -/
namespace QP.RAM
set_option autoImplicit false
variable {A : Type}

-- Six Boolean reductions, accumulated in one finite state.
structure Sums where
  tt : Bool
  tf : Bool
  ft : Bool
  ff : Bool
  someGap : Bool
  everyGap : Bool

def seed (c : Role) : Sums :=
  ⟨mode true c, mode true c, mode false c, mode false c, false, true⟩

def combine (u b d : Bool) := if u then b && d else b || d

def extend (c : Role) (x : Row) (s : Sums) : Sums :=
  ⟨combine (mode true c) x.tt s.tt, combine (mode true c) x.tf s.tf,
   combine (mode false c) x.ft s.ft, combine (mode false c) x.ff s.ff,
   x.gap || s.someGap, x.gap && s.everyGap⟩

def finish (c : Role) (atCut : Bool) (s : Sums) : Row :=
  ⟨s.tt,s.tf,s.ft,s.ff,if atCut then (s.tt && !s.ft) || (s.tf && !s.ff) else
    match c with
    | .U => s.tt && s.someGap
    | .E => !s.ff && s.someGap
    | .C => s.everyGap⟩

inductive Tag where
  | nil
  | bit (b : Bool)
  | role (c : Role)
  | row (x : Row)
  | acc (c : Role) (s : Sums)
  | fn (p : Bits)
  | pending (p : Bits) (c : Role)

inductive Gate where
  | seed | extend | finish | prepare | pass | mark | gap

-- A fixed two-input table. No table entry can inspect an address or a label.
def gate : Gate → Tag → Tag → Tag
  | .seed, .role c, _ => .acc c (seed c)
  | .extend, .row x, .acc c s => .acc c (extend c x s)
  | .finish, .bit b, .acc c s => .row (finish c b s)
  | .prepare, .fn p, .role c => .pending p c
  | .pass, .pending p c, .row x => .fn (pass p c x.gap)
  | .mark, .fn p, .row x => .bit (applyBits p x.top)
  | .gap, .row x, _ => .bit x.gap
  | _, _, _ => .nil

inductive Scalar (A : Type) where
  | label (a : A)
  | num (n : Nat)
  | tag (t : Tag)

def Scalar.view : Scalar A → Tag
  | .tag t => t
  | .num n => .bit (n == 0)
  | .label _ => .bit false

def Scalar.pred : Scalar A → Scalar A
  | .num n => .num (n-1)
  | _ => .tag .nil

def emptyTag : Tag → Bool
  | .nil | .bit true => true
  | _ => false

inductive Slot (A : Type) where
  | data (s : Scalar A)
  | ptr (i : Nat)

def Slot.view : Slot A → Tag
  | .data s => s.view
  | .ptr _ => .bit false

def Slot.pred : Slot A → Slot A
  | .data s => .data s.pred
  | .ptr _ => .data (.tag .nil)

structure Heap (A : Type) where
  next : Nat
  read : Nat → Slot A

def blank : Heap A := ⟨0,fun _ => .data (.tag .nil)⟩

def store (m : Heap A) (x : Slot A) : Heap A :=
  ⟨m.next+1, fun i => if i=m.next then x else m.read i⟩

def load (m : Heap A) (right : Bool) : Slot A → Slot A
  | .ptr i => m.read (if right then i+1 else i)
  | .data _ => .data (.tag .nil)

inductive Phase where | up | down
inductive PC where
  | boot
  | visit (p : Phase) | leaf (p : Phase) | enter (p : Phase)
  | kids (p : Phase) | empty (p : Phase) | child (p : Phase)
  | back (p : Phase) | resume (p : Phase) | done (p : Phase)
  | give (p : Phase) | node (p : Phase) | cons (p : Phase)
  | halt

inductive Instr where
  | root | lit (t : Tag) | read (right : Bool) | pred
  | first | second | alu (g : Gate)
  | jump (q : PC) | branch (yes no : PC)

structure State (A : Type) where
  code : List Instr
  mem : Heap A
  root : Slot A
  temp : List (Slot A)

abbrev ROM := PC → List Instr

-- An instruction can access at most one heap word. The two stores for a
-- pair are consecutive. The second replaces its operand by the base address.
def tick (rom : ROM) : State A → State A
  | ⟨.root::is,m,x,st⟩ => ⟨is,m,x,x::st⟩
  | ⟨.lit t::is,m,x,st⟩ => ⟨is,m,x,.data (.tag t)::st⟩
  | ⟨.read b::is,m,x,y::st⟩ => ⟨is,m,x,load m b y::st⟩
  | ⟨.pred::is,m,x,y::st⟩ => ⟨is,m,x,y.pred::st⟩
  | ⟨.alu g::is,m,x,y::z::st⟩ => ⟨is,m,x,.data (.tag (gate g y.view z.view))::st⟩
  | ⟨.first::is,m,x,y::st⟩ => ⟨is,store m y,x,st⟩
  | ⟨.second::is,m,x,y::st⟩ => ⟨is,store m y,x,.ptr (m.next-1)::st⟩
  | ⟨.jump q::_,m,_,[y]⟩ => ⟨rom q,m,y,[]⟩
  | ⟨.branch u v::_,m,x,[y]⟩ => ⟨rom (if emptyTag y.view then u else v),m,x,[]⟩
  | s => s

def run {B : Type} (f : B → B) : Nat → B → B
  | 0, x => x
  | k+1, x => run f k (f x)

variable {B : Type} {f : B → B} {n m : Nat} {x y z : B}

theorem run_add (f : B → B) (n m : Nat) (x : B) :
    run f (n+m) x = run f m (run f n x) := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih => rw [Nat.succ_add,run,run,ih]

def Within (f : B → B) (n : Nat) (x y : B) := ∃ k ≤ n, run f k x = y

theorem one (h : f x = y) : Within f 1 x y := ⟨1,Nat.le_refl _,h⟩

theorem chain (h : Within f n x y) (g : Within f m y z) :
    Within f (n+m) x z := by
  obtain ⟨i,hi,e⟩ := h
  obtain ⟨j,hj,d⟩ := g
  exact ⟨i+j,Nat.add_le_add hi hj,by rw [run_add,e,d]⟩

theorem widen (h : Within f n x y) (e : n ≤ m) : Within f m x y := by
  obtain ⟨k,l,s⟩ := h
  exact ⟨k,Nat.le_trans l e,s⟩

-- Symbolic pairs are used only for the simulation proof.
inductive Val (A : Type) where
  | data (s : Scalar A)
  | pair (l r : Val A)

def Val.view : Val A → Tag
  | .data s => s.view
  | .pair _ _ => .bit false

def Val.pred : Val A → Val A
  | .data s => .data s.pred
  | .pair _ _ => .data (.tag .nil)

def Val.field (b : Bool) : Val A → Val A
  | .pair l r => if b then r else l
  | .data _ => .data (.tag .nil)

def atom (t : Tag) : Val A := .data (.tag t)

inductive Rep (h : Heap A) : Slot A → Val A → Prop where
  | data (s) : Rep h (.data s) (.data s)
  | pair {i u v} : i+1 < h.next → Rep h (h.read i) u → Rep h (h.read (i+1)) v →
      Rep h (.ptr i) (.pair u v)

def Ext (h k : Heap A) := h.next ≤ k.next ∧ ∀ i, i < h.next → k.read i = h.read i

variable {h k j : Heap A} {a b : Slot A} {u v : Val A}

theorem same (h : Heap A) : Ext h h := ⟨Nat.le_refl _,fun _ _ => rfl⟩
theorem later (p : Ext h k) (q : Ext k j) : Ext h j :=
  ⟨Nat.le_trans p.1 q.1,fun i hi => (q.2 i (Nat.lt_of_lt_of_le hi p.1)).trans (p.2 i hi)⟩

theorem fresh (h : Heap A) (a : Slot A) : Ext h (store h a) :=
  ⟨Nat.le_succ _,fun _ hi => ite_eq_right (Nat.ne_of_lt hi)⟩

theorem keep (p : Ext h k) (r : Rep h a u) : Rep k a u := by
  induction r with
  | data s => exact .data s
  | @pair i u v hi _ _ l r =>
    exact .pair (Nat.lt_of_lt_of_le hi p.1)
      (by rw [p.2 i (by omega)]; exact l) (by rw [p.2 (i+1) hi]; exact r)

theorem allocate (ra : Rep h a u) (rb : Rep h b v) :
    Rep (store (store h a) b) (.ptr h.next) (.pair u v) := by
  have e := later (fresh h a) (fresh (store h a) b)
  exact .pair (Nat.lt_succ_self _) (by simpa [store] using keep e ra)
    (by simpa [store] using keep e rb)

theorem read_ok (p : Rep h a u) (d : Bool) :
    Rep h (load h d a) (u.field d) := by
  cases p with
  | data s => exact .data _
  | pair _ l r => cases d; exact l; exact r

theorem view_ok (p : Rep h a u) : a.view = u.view := by cases p <;> rfl
theorem pred_ok (p : Rep h a u) : Rep h a.pred u.pred := by cases p <;> exact .data _

-- The source language is first order. Its constructors are the complete
-- instruction selection rules. In particular, there is no host function call.
inductive Expr where
  | root | lit (t : Tag) | field (d : Bool) (e : Expr) | pred (e : Expr)
  | pair (l r : Expr) | alu (g : Gate) (l r : Expr)

def eval (w : Val A) : Expr → Val A
  | .root => w
  | .lit t => atom t
  | .field b e => (eval w e).field b
  | .pred e => (eval w e).pred
  | .pair l r => .pair (eval w l) (eval w r)
  | .alu g l r => atom (gate g (eval w l).view (eval w r).view)

def emit : Expr → List Instr
  | .root => [.root]
  | .lit t => [.lit t]
  | .field b e => emit e ++ [.read b]
  | .pred e => emit e ++ [.pred]
  | .pair l r => emit r ++ emit l ++ [.first,.second]
  | .alu g l r => emit r ++ emit l ++ [.alu g]

theorem emit_ok (e : Expr) (rom : ROM) (p : Rep h a u) (is : List Instr) (st : List (Slot A)) :
    ∃ k b, Ext h k ∧ Rep k b (eval u e) ∧
      run (tick rom) (emit e).length ⟨emit e ++ is,h,a,st⟩ = ⟨is,k,a,b::st⟩ := by
  induction e generalizing h is st with
  | root => exact ⟨h,a,same h,p,rfl⟩
  | lit t => exact ⟨h,_,same h,.data _,rfl⟩
  | field d e ih =>
    obtain ⟨k,b,hk,pb,r⟩ := ih p (.read d::is) st
    refine ⟨k,_,hk,read_ok pb d,?_⟩
    rw [emit,List.length_append,List.append_assoc,List.cons_append,List.nil_append,run_add,r]; rfl
  | pred e ih =>
    obtain ⟨k,b,hk,pb,r⟩ := ih p (.pred::is) st
    refine ⟨k,_,hk,pred_ok pb,?_⟩
    rw [emit,List.length_append,List.append_assoc,List.cons_append,List.nil_append,run_add,r]; rfl
  | pair l r il ir =>
    obtain ⟨k,b,hk,pb,s⟩ := ir p (emit l ++ .first::.second::is) st
    obtain ⟨j,c,kj,pc,t⟩ := il (keep hk p) (.first::.second::is) (b::st)
    refine ⟨_,_,later (later hk kj) (later (fresh j c) (fresh _ b)),allocate pc (keep kj pb),?_⟩
    simp only [emit,List.length_append,List.append_assoc,List.cons_append,List.nil_append,run_add]
    rw [s,t]; rfl
  | alu g l r il ir =>
    obtain ⟨k,b,hk,pb,s⟩ := ir p (emit l ++ .alu g::is) st
    obtain ⟨j,c,kj,pc,t⟩ := il (keep hk p) (.alu g::is) (b::st)
    refine ⟨j,.data (.tag (gate g c.view b.view)),later hk kj,?_,?_⟩
    · rw [view_ok pb,view_ok pc]; exact .data _
    simp only [emit,List.length_append,List.append_assoc,List.cons_append,List.nil_append,run_add]
    rw [s,t]; rfl

inductive Block where
  | stop
  | go (pc : PC) (e : Expr)
  | branch (e : Expr) (yes no : PC)

abbrev Program := PC → Block

def assemble : Block → List Instr
  | .stop => []
  | .go q e => emit e ++ [.jump q]
  | .branch e y n => emit e ++ [.branch y n]

def code (P : Program) : ROM := fun q => assemble (P q)

def step (P : Program) (s : PC × Val A) : PC × Val A :=
  match P s.1 with
  | .stop => s
  | .go q e => (q,eval s.2 e)
  | .branch e y n => (if emptyTag (eval s.2 e).view then y else n,s.2)

def start (P : Program) (q : PC) (h : Heap A) (a : Slot A) : State A :=
  ⟨code P q,h,a,[]⟩

theorem block_ok (P : Program) (q : PC) (p : Rep h a u) :
    ∃ k b, Rep k b (step P (q,u)).2 ∧
      run (tick (code P)) (code P q).length (start P q h a) =
        start P (step P (q,u)).1 k b := by
  cases e : P q with
  | stop =>
    refine ⟨h,a,by simpa [step,e] using p,?_⟩
    simp [start,code,e,assemble,run,step]
  | go d t =>
    obtain ⟨k,b,_,s,r⟩ := emit_ok t (code P) p [.jump d] []
    refine ⟨k,b,by simpa [step,e] using s,?_⟩
    have z : code P q = emit t ++ [.jump d] := by rw [code,e,assemble]
    simp only [step,e,start,z,List.length_append,run_add,r]
    rfl
  | branch t d f =>
    obtain ⟨k,b,hk,s,r⟩ := emit_ok t (code P) p [.branch d f] []
    refine ⟨k,a,by simpa [step,e] using keep hk p,?_⟩
    have z : code P q = emit t ++ [.branch d f] := by rw [code,e,assemble]
    simp only [step,e,start,z,List.length_append,run_add,r]
    rw [← view_ok s]; rfl

theorem simulate {P : Program} {K : Nat} (bd : ∀ q, (code P q).length ≤ K)
    {s t : PC × Val A} (path : Within (step P) n s t) (p : Rep h a s.2) :
    ∃ k b, Rep k b t.2 ∧
      Within (tick (code P)) (K*n) (start P s.1 h a) (start P t.1 k b) := by
  obtain ⟨i,hi,rfl⟩ := path
  suffices ∃ k b, Rep k b (run (step P) i s).2 ∧
      Within (tick (code P)) (K*i) (start P s.1 h a)
        (start P (run (step P) i s).1 k b) by
    obtain ⟨k,b,r,g⟩ := this
    exact ⟨k,b,r,widen g (Nat.mul_le_mul_left _ hi)⟩
  clear hi
  induction i generalizing h a s with
  | zero => exact ⟨h,a,p,0,Nat.zero_le _,rfl⟩
  | succ i ih =>
    obtain ⟨k,b,r,g⟩ := block_ok P s.1 p
    obtain ⟨j,c,v,z⟩ := ih (s:=step P s) r
    exact ⟨j,c,v,widen (chain (n:=K) ⟨_,bd s.1,g⟩ z) (by rw [Nat.mul_succ,Nat.add_comm]; exact Nat.le_refl _)⟩

-- An allocated pair costs two words. This size counts no sharing.
def words : Val A → Nat
  | .data _ => 0
  | .pair x y => words x + words y + 2

-- Control and scratch space remain bounded even between block boundaries.
def Space (K : Nat) (s : State A) := s.code.length + s.temp.length ≤ K

theorem step_bounds {rom : ROM} {K : Nat} (bd : ∀ q, (rom q).length ≤ K)
    (s : State A) (e : Space K s) :
    Space K (tick rom s) ∧ (tick rom s).mem.next ≤ s.mem.next + 1 := by
  rcases s with ⟨is,h,x,st⟩
  simp only [Space,tick] at *
  split <;> simp_all only [State.mk.injEq] <;>
    (try simp_all only [List.length_cons,List.length_nil,Nat.add_zero,store]) <;>
    constructor <;> first | exact True.intro | omega

theorem bounds {rom : ROM} {K : Nat} (bd : ∀ q, (rom q).length ≤ K)
    (s : State A) (e : Space K s) (i : Nat) :
    Space K (run (tick rom) i s) ∧ (run (tick rom) i s).mem.next ≤ s.mem.next + i := by
  induction i generalizing s with
  | zero => exact ⟨e,Nat.le_refl _⟩
  | succ i ih =>
    obtain ⟨u,v⟩ := step_bounds bd s e
    obtain ⟨j,k⟩ := ih _ u
    exact ⟨j,by rw [run]; omega⟩

end QP.RAM

/-! ## PrefixProgram -/

/-! The two tree passes are one fixed program with two modes. All frames,
lists, input nodes, result nodes and intermediate tables use the same
two-word allocation primitive. The input is the word, cutoff and explicit
tree. There are no precomputed subtree answers in the input. -/
namespace QP.RAM
set_option autoImplicit false
variable {A B : Type}
open Expr Phase

def L := Expr.field false
def R := Expr.field true
def nilE := lit .nil
def other := lit (.bit false)
def args (e x k : Expr) := pair e (pair x k)
def env := L root
def arg := L (R root)
def cont := R (R root)
def value := L root
def frame := R (R root)
def tabRow (x : Expr) := R (L x)
def nextEnv (e : Expr) := pair (R (L e)) (pred (R e))

-- In the upwards pass the environment is (word pointer, cutoff).
-- In the downwards pass it also contains the inherited Boolean map.
def cut : Phase → Expr
  | .up => L env
  | .down => R (L env)

def terminal : Phase → Expr
  | .up => pair (pair (L arg) (lit (.row ⟨true,false,true,false,false⟩))) nilE
  | .down => pair (pair (L (L arg)) (alu .mark (R env) (tabRow arg))) nilE

def initial : Phase → Expr
  | .up => pair nilE (alu .seed (L (L env)) nilE)
  | .down => nilE

def descend : Phase → Expr
  | .up => nextEnv env
  | .down => pair (nextEnv (L env))
      (alu .pass (alu .prepare (R env) (L (L (L env)))) (tabRow (L arg)))

-- A completed list carries the six reductions as a single finite tag
-- on the way up. On the way down it contains just the output pointers.
def gather : Phase → Expr
  | .up => pair (pair (L frame) (L value))
      (alu .extend (tabRow (L frame)) (R value))
  | .down => pair (L frame) value

def makeNode : Phase → Expr
  | .up => pair (pair (L (L (R frame))) (alu .finish (R (L frame)) (R value))) (L value)
  | .down => pair (pair (L (L (L (R frame)))) other) value

def program : Program
  | .boot => .go (.visit .up) (args (L root) (R root) (pair nilE (L root)))
  | .visit p => .branch (cut p) (.leaf p) (.enter p)
  | .leaf p => .go (.back p) (pair (terminal p) cont)
  | .enter p => .go (.kids p) (args env (R arg) (pair nilE root))
  | .kids p => .branch arg (.empty p) (.child p)
  | .empty p => .go (.give p) (pair (initial p) cont)
  | .child p => .go (.visit p) (args (descend p) (L arg)
      (pair other (args env (R arg) cont)))
  | .back p => .branch (L (R root)) (.done p) (.resume p)
  | .resume p => .go (.kids p) (args (L frame) (L (R frame))
      (pair other (pair value (R (R frame)))))
  | .give p => .branch (L (R root)) (.node p) (.cons p)
  | .cons p => .go (.give p) (pair (gather p) (R frame))
  | .node p => .go (.back p) (pair (makeNode p) (R (R frame)))
  | .done .up => .go (.visit .down) (args (pair frame (lit (.fn (false,true)))) value
      (pair nilE (alu .gap (tabRow value) nilE)))
  | .done .down => .go .halt (pair frame value)
  | .halt => .stop

-- The size is computed from the actual compiled instruction lists.
theorem block_bound (q : PC) : (code program q).length ≤ 55 := by
  cases q <;> (try rename_i p; cases p) <;> decide

abbrev nilV : Val A := atom .nil
abbrev tagV : Val A := atom (.bit false)
def triple (e x k : Val A) := Val.pair e (.pair x k)
def call (p : Phase) (e x k : Val A) := (PC.visit p,triple e x k)
def ret (p : Phase) (y k : Val A) := (PC.back p,Val.pair y k)
def loop (p : Phase) (e l k : Val A) := (PC.kids p,triple e l k)
def give (p : Phase) (y k : Val A) := (PC.give p,Val.pair y k)
def kNode (e x k : Val A) := Val.pair nilV (triple e x k)
def kHead (e l k : Val A) := Val.pair tagV (triple e l k)
def kTail (y k : Val A) := Val.pair tagV (.pair y k)

abbrev Path (n : Nat) (x y : PC × Val A) := Within (step program) n x y
def stopping (p : Phase) (e x k : Val A) :=
  emptyTag (eval (triple e x k) (cut p)).view

theorem atLeaf (p : Phase) (e x k : Val A) (test : stopping p e x k = true) :
    Path 2 (call p e x k) (ret p (eval (triple e x k) (terminal p)) k) := by
  have a : step program (call p e x k) = (.leaf p,triple e x k) := by
    unfold stopping at test
    simp only [call,step,program,test,ite_true]
  exact chain (one a) (one rfl)

theorem atNode (p : Phase) (e x k y : Val A) (test : stopping p e x k = false)
    {n : Nat} (kids : Path n (loop p e (x.field true) (kNode e x k)) (give p y (kNode e x k))) :
    Path (2+n+2) (call p e x k)
      (ret p (eval (.pair y (kNode e x k)) (makeNode p)) k) := by
  have a : step program (call p e x k) = (.enter p,triple e x k) := by
    unfold stopping at test
    simp [call,step,program,test]
  exact chain (chain (chain (one a) (one rfl)) kids) ⟨2,Nat.le_refl _,rfl⟩

theorem atNil (p : Phase) (e k : Val A) :
    Path 2 (loop p e nilV k) (give p (eval (triple e nilV k) (initial p)) k) :=
  ⟨2,Nat.le_refl _,rfl⟩

theorem atCons (p : Phase) (e x l k y z : Val A) {n m : Nat}
    (hd : Path n (call p (eval (triple e (.pair x l) k) (descend p)) x (kHead e l k))
      (ret p y (kHead e l k)))
    (tl : Path m (loop p e l (kTail y k)) (give p z (kTail y k))) :
    Path (2+n+2+m+2) (loop p e (.pair x l) k)
      (give p (eval (.pair z (kTail y k)) (gather p)) k) := by
  exact chain (chain (chain (chain ⟨2,Nat.le_refl _,rfl⟩ hd) ⟨2,Nat.le_refl _,rfl⟩) tl)
    ⟨2,Nat.le_refl _,rfl⟩

def pack (xs : List (Val A)) := xs.foldr Val.pair nilV

def tree (f : B → Val A) : Tree B → Val A
  | .node x ts => .pair (f x) (pack (ts.map (tree f)))

def lab (a : A) : Val A := .data (.label a)
def raw (t : Tree A) := tree lab t
def table (t : Table A) := tree (fun x => .pair (lab x.1) (atom (.row x.2))) t
def marked (t : Tree (A × Bool)) := tree (fun x => .pair (lab x.1) (atom (.bit x.2))) t

theorem raw_node (a : A) (ts : List (Tree A)) :
    raw (.node a ts) = .pair (lab a) (pack (ts.map raw)) := by
  unfold raw; rw [tree]

theorem table_node (a : A) (b : Row) (ts : List (Table A)) :
    table (.node (a,b) ts) = .pair (.pair (lab a) (atom (.row b))) (pack (ts.map table)) := by
  unfold table; rw [tree]

theorem marked_node (a : A) (b : Bool) (ts : List (Tree (A × Bool))) :
    marked (.node (a,b) ts) = .pair (.pair (lab a) (atom (.bit b))) (pack (ts.map marked)) := by
  unfold marked; rw [tree]

def context (w : Word) (r : Nat) : Val A :=
  .pair (pack (w.map (fun c => atom (.role c)))) (.data (.num r))
def inheritMap (w : Word) (r : Nat) (p : Bits) : Val A :=
  .pair (context w r) (atom (.fn p))
def input (w : Word) (r : Nat) (t : Tree A) := Val.pair (context w r) (raw t)
def output (z : Bool × Tree (A × Bool)) := Val.pair (atom (.bit z.1)) (marked z.2)

def aggregate (c : Role) : List (Table A) → Sums
  | [] => seed c
  | t::ts => extend c t.val.2 (aggregate c ts)

theorem fold_cons (u : Bool) (f : B → Bool) (x : B) (xs : List B) :
    foldQ u (x::xs) f = combine u (f x) (foldQ u xs f) := by
  cases u <;> simp [foldQ,combine]

theorem aggregate_eq (c : Role) (ts : List (Table A)) :
    aggregate c ts =
      ⟨foldQ (mode true c) ts (fun t => t.val.2.tt),
       foldQ (mode true c) ts (fun t => t.val.2.tf),
       foldQ (mode false c) ts (fun t => t.val.2.ft),
       foldQ (mode false c) ts (fun t => t.val.2.ff),
       ts.any (fun t => t.val.2.gap),ts.all (fun t => t.val.2.gap)⟩ := by
  induction ts with
  | nil => cases c <;> rfl
  | cons t ts ih =>
    simp only [aggregate,ih,extend,fold_cons,List.any_cons,List.all_cons]

theorem row_ok (c : Role) (r : Nat) (ts : List (Table A)) :
    finish c (r == 0) (aggregate c ts) = stepRow c r ts := by
  rw [aggregate_eq]
  cases r <;> cases c <;> rfl

def batch (c : Role) (ts : List (Table A)) : Val A :=
  .pair (pack (ts.map table)) (atom (.acc c (aggregate c ts)))

theorem gather_up (c : Role) (t : Table A) (ts : List (Table A)) (k : Val A) :
    eval (.pair (batch c ts) (kTail (table t) k)) (gather .up) = batch c (t::ts) := by
  rcases t with ⟨⟨a,b⟩,cs⟩
  rw [table_node]
  simp only [batch,List.map_cons,table_node]
  rfl

-- The machine fuses the six scans. The original list traversal alone
-- covers all list control, including return and construction of each cell.
theorem upward (w : Word) (r : Nat) (t : Tree A) (k : Val A) :
    Path (6*(Cost.up w r t).ticks) (call .up (context w r) (raw t) k)
      (ret .up (table (Cost.up w r t).val) k) := by
  induction w generalizing r t k with
  | nil =>
    cases t with
    | node a ts =>
      rw [raw_node,Cost.up]
      simp only [table_node,Tree.val]
      exact widen (atLeaf .up _ _ _ rfl) (by decide)
  | cons c w ih =>
    have lists (ts : List (Tree A)) (j : Val A) :
        Path (6*(Cost.collect (Cost.up w (r-1)) ts).ticks)
          (loop .up (context (c::w) r) (pack (ts.map raw)) j)
          (give .up (batch c (Cost.collect (Cost.up w (r-1)) ts).val) j) := by
      induction ts generalizing j with
      | nil => exact widen (atNil .up _ _) (by simp [Cost.collect])
      | cons a ts hl =>
        let rest := pack (ts.map raw)
        let y := (Cost.up w (r-1) a).val
        have g := atCons .up (context (c::w) r) (raw a) rest j (table y) _
          (ih (r-1) a (kHead (context (c::w) r) rest j)) (hl (kTail (table y) j))
        rw [gather_up] at g
        rw [Cost.collect]
        exact widen g (by dsimp; omega)
    cases t with
    | node a ts =>
      rw [raw_node,Cost.up]
      simp only [Tree.kids,Tree.val,Cost.row_eq,table_node]
      let cs := (Cost.collect (Cost.up w (r-1)) ts).val
      let x := Val.pair (lab a) (pack (ts.map raw))
      have g := atNode .up (context (c::w) r) x k (batch c cs) rfl
        (lists ts (kNode (context (c::w) r) x k))
      rw [← row_ok]
      exact widen g (by omega)

theorem downward (w : Word) (r : Nat) (hr : r ≤ w.length)
    (p : Bits) (t : Table A) (k : Val A) :
    Path (6*(Cost.downPass w r p t).ticks) (call .down (inheritMap w r p) (table t) k)
      (ret .down (marked (Cost.downPass w r p t).val) k) := by
  induction r generalizing w p t k with
  | zero =>
    rcases t with ⟨⟨a,b⟩,ts⟩
    rw [table_node,Cost.downPass]
    simp only [marked_node,Tree.val]
    exact widen (atLeaf .down _ _ _ rfl) (by decide)
  | succ r ih =>
    cases w with
    | nil => simp at hr
    | cons c w =>
      have hr' := Nat.le_of_succ_le_succ hr
      let f := fun s : Table A => Cost.downPass w r (pass p c s.val.2.gap) s
      let e : Val A := inheritMap (c::w) (r+1) p
      have lists (ts : List (Table A)) (j : Val A) :
          Path (6*(Cost.collect f ts).ticks) (loop .down e (pack (ts.map table)) j)
            (give .down (pack ((Cost.collect f ts).val.map marked)) j) := by
        induction ts generalizing j with
        | nil => exact widen (atNil .down _ _) (by simp [Cost.collect])
        | cons a ts hl =>
          rcases a with ⟨⟨v,d⟩,ss⟩
          let a : Table A := .node (v,d) ss
          let rest := pack (ts.map table)
          let y := marked (f a).val
          have hd := ih w hr' (pass p c d.gap) a (kHead e rest j)
          have g := atCons .down e (table a) rest j y _ (n:=6*(f a).ticks)
            (by unfold a at *; rw [table_node] at *; exact hd) (hl (kTail y j))
          rw [Cost.collect]
          exact widen g (by dsimp [f,a]; omega)
      rcases t with ⟨⟨a,b⟩,ts⟩
      rw [table_node,Cost.downPass]
      simp only [Tree.kids,Tree.val,marked_node]
      let x := Val.pair (.pair (lab a) (atom (.row b))) (pack (ts.map table))
      have g := atNode .down e x k _ rfl (lists ts (kNode e x k))
      exact widen g (by change 2 + 6*(Cost.collect f ts).ticks + 2 ≤ 6*(1+(Cost.collect f ts).ticks); omega)

theorem passes (w : Word) (r : Nat) (t : Tree A) (hr : r ≤ w.length) :
    Path (6*(Cost.algorithm w r t).ticks) (.boot,input w r t)
      (.halt,output (Cost.algorithm w r t).val) := by
  let e : Val A := context w r
  let z := (Cost.up w r t).val
  let y := (Cost.downPass w r (false,true) z).val
  let k := Val.pair nilV e
  let j := Val.pair nilV (atom (.bit z.val.2.gap)) (A:=A)
  have s : Path 1 (.boot,input w r t) (call .up e (raw t) k) := ⟨1,Nat.le_refl _,rfl⟩
  have a := upward w r t k
  have b : Path 2 (ret .up (table z) k) (call .down (inheritMap w r (false,true)) (table z) j) := by
    unfold j
    rcases z with ⟨⟨v,d⟩,ts⟩
    rw [table_node]
    exact ⟨2,Nat.le_refl _,rfl⟩
  have c := downward w r hr (false,true) z j
  have d : Path 2 (ret .down (marked y) j) (.halt,output (Cost.algorithm w r t).val) :=
    ⟨2,Nat.le_refl _,rfl⟩
  exact widen (chain (chain (chain (chain s a) b) c) d) (by dsimp [Cost.algorithm,z]; omega)

end QP.RAM

/-! ## PrefixTime -/

/-! The word-machine version of Proposition 10. Time is the number of
iterations of tick, starting with an already supplied explicit input.
The theorem is uniform over all layouts representing that input. -/
namespace QP.RAM
set_option autoImplicit false
variable {A : Type}

-- Initial layouts exist. A dense layout stores two words per letter,
-- node and edge, plus the two pairs connecting word, cutoff and root.
def layout (h : Heap A) : Val A → Heap A × Slot A
  | .data d => (h,.data d)
  | .pair x y =>
    let p := layout h x
    let q := layout p.1 y
    (store (store q.1 p.2) q.2,.ptr q.1.next)

theorem layout_ok (v : Val A) (h : Heap A) :
    let s := layout h v
    Ext h s.1 ∧ Rep s.1 s.2 v ∧ s.1.next = h.next + words v := by
  induction v generalizing h with
  | data d => exact ⟨same h,.data _,rfl⟩
  | pair l r il ir =>
    obtain ⟨p,q,a⟩ := il h
    obtain ⟨d,e,b⟩ := ir (layout h l).1
    rw [layout]
    exact ⟨later (later p d) (later (fresh _ _) (fresh _ _)),
      allocate (keep d q) e,by dsimp only [store,words]; omega⟩

theorem context_words (w : Word) (r : Nat) :
    words (context (A:=A) w r) = 2*w.length+2 := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [context,List.map_cons,pack,List.foldr_cons,words,atom,List.length_cons] at *
    omega

theorem raw_words (w : Word) (t : Tree A) (ht : Proper w t) :
    words (raw t) = 2*(nodes w t+edges w t) := by
  induction w generalizing t with
  | nil =>
    rcases t with ⟨a,ts⟩
    change ts = [] at ht
    subst ts
    rw [raw_node]; rfl
  | cons c w ih =>
    rcases t with ⟨a,ts⟩
    have lists (xs : List (Tree A)) (hs : ∀ u ∈ xs, Proper w u) :
        words (pack (xs.map raw)) =
          2*((xs.map (nodes w)).sum+xs.length+(xs.map (edges w)).sum) := by
      induction xs with
      | nil => rfl
      | cons x us hu =>
        have k := ih x (hs x (by simp))
        have z := hu (fun u h => hs u (List.mem_cons_of_mem _ h))
        simp only [pack,List.map_cons,List.foldr_cons,words,List.sum_cons,List.length_cons] at z ⊢
        omega
    rw [Proper] at ht
    have z := lists ts ht.2
    rw [raw_node]
    simp only [words,lab,nodes,edges,Tree.kids]
    omega

def loadInput (w : Word) (r : Nat) (t : Tree A) := layout blank (input w r t)

theorem input_size (w : Word) (r : Nat) (t : Tree A) (ht : Proper w t) :
    let s := loadInput w r t
    Rep s.1 s.2 (input w r t) ∧ s.1.next = 2*Cost.inputSize w t + 4 := by
  obtain ⟨_,a,b⟩ := layout_ok (input w r t) blank
  refine ⟨a,?_⟩
  rw [input,words,context_words,raw_words w t ht] at b
  dsimp only [loadInput,Cost.inputSize,input,blank] at b ⊢
  omega

theorem unique_rep {h : Heap A} {a : Slot A} {u v : Val A}
    (p : Rep h a u) (q : Rep h a v) : u = v := by
  induction p generalizing v with
  | data d => cases q; rfl
  | pair _ _ _ il ir =>
    cases q with
    | pair _ l r => rw [il l,ir r]

theorem data_ok {h : Heap A} {a : Slot A} {x : Scalar A} (p : Rep h a (.data x)) :
    a = .data x := by cases p; rfl

-- The machine has no instrumentation field. Its state is
-- obtained by actually iterating a fixed transition function.
def execute (h : Heap A) (a : Slot A) (j : Nat) :=
  run (tick (code program)) j (start program .boot h a)

theorem resources (h : Heap A) (a : Slot A) (j : Nat) :
    let s := execute h a j
    s.temp.length ≤ 55 ∧ s.mem.next ≤ h.next + j := by
  have e := bounds block_bound (start program .boot h a) (by exact block_bound .boot) j
  exact ⟨Nat.le_trans (Nat.le_add_left _ _) e.1,e.2⟩

theorem instruction_bound (w : Word) (r : Nat) (t : Tree A) (hr : r ≤ w.length)
    {h : Heap A} {a : Slot A} (enc : Rep h a (input w r t)) :
    ∃ j ≤ 330*(Cost.algorithm w r t).ticks,
      let s := execute h a j
      s.code = [] ∧ s.temp = [] ∧ Rep s.mem s.root (output (Cost.algorithm w r t).val) := by
  obtain ⟨k,b,d,j,bj,stop⟩ := simulate block_bound (passes w r t hr) enc
  refine ⟨j,by omega,?_⟩
  unfold execute
  rw [stop]
  exact ⟨rfl,rfl,d⟩

def Valid (t : Tree A) (w : Word) (r : Nat) :=
  ∀ f : List A → Prop, QP.run (treeScope t) w true (fun xs => f (xs.take r)) →
    QP.run (treeScope t) w false (fun xs => f (xs.take r))

theorem valid_iff (t : Tree A) (w : Word) (r : Nat) :
    Valid t w r ↔ ¬ Can (treeScope t) w r := by
  constructor
  · rintro h ⟨f,p,q⟩
    exact q (h f p)
  · intro h f p
    exact Classical.byContradiction (fun q => h ⟨f,p,q⟩)

-- The conclusion refers only to the instruction machine, the paper's
-- input size, unrestricted prefix predicates and the returned marks.
theorem proposition10 (w : Word) (r : Nat) (t : Tree A) (ht : Proper w t) (hr : r ≤ w.length)
    {h : Heap A} {a : Slot A} (enc : Rep h a (input w r t)) :
    ∃ j ≤ 3960*(w.length + nodes w t + edges w t),
      let s := execute h a j
      s.code = [] ∧ s.temp = [] ∧
      ∃ (fail : Bool) (marks : Tree (A × Bool)),
        Rep s.mem s.root (output (fail,marks)) ∧
        load s.mem false s.root = .data (.tag (.bit fail)) ∧
        (fail=false ↔ Valid t w r) ∧
        (fail=true ↔ Gap (treeScope t) w (fun xs => Reads marks (xs.take r) true)) := by
  obtain ⟨j,bj,stop,empty,rep⟩ := instruction_bound w r t hr enc
  obtain ⟨b,y,z⟩ := Cost.returned r (covered ht) hr
  unfold Cost.inputSize at b
  let out := (Cost.algorithm w r t).val
  refine ⟨j,by omega,stop,empty,out.1,out.2,rep,?_,?_,z⟩
  · have hb := read_ok rep false
    change Rep _ _ (.data (.tag (.bit out.1))) at hb
    exact data_ok hb
  · rw [valid_iff,← y]
    exact Bool.eq_false_iff

end QP.RAM

/-! ## WordBounds -/

/-! Word widths on the packed representation. Identifiers are opaque input
words. All generated pointers and counters stay within a linear range,
including during intermediate instructions, before the halt. -/
namespace QP.RAM
set_option autoImplicit false
variable {A : Type}

def small (b : Nat) : Scalar A → Prop
  | .num n => n ≤ b
  | _ => True

def sized (b : Nat) : Val A → Prop
  | .data x => small b x
  | .pair x y => sized b x ∧ sized b y

def fits (b : Nat) : Slot A → Prop
  | .ptr i => i ≤ b
  | .data x => small b x

def bounded (b : Nat) (h : Heap A) := ∀ i, fits b (h.read i)
def operands (b : Nat) : List (Slot A) → Prop
  | [] => True
  | x::xs => fits b x ∧ operands b xs
def Fits (b : Nat) (s : State A) :=
  bounded b s.mem ∧ fits b s.root ∧ operands b s.temp

variable {b : Nat} {h : Heap A} {x : Slot A}

theorem store_fits (m : bounded b h) (p : fits b x) : bounded b (store h x) := by
  intro i
  simp only [store]
  split
  · exact p
  · exact m i

theorem load_fits (m : bounded b h) (d : Bool) (y : Slot A) : fits b (load h d y) := by
  cases y with
  | data => exact True.intro
  | ptr => exact m _

theorem pred_fits (p : fits b x) : fits b x.pred := by
  rcases x with (s|i)
  · cases s <;> simp only [fits,Slot.pred,Scalar.pred,small] at p ⊢ <;> first | trivial | omega
  · exact True.intro

theorem preserve (rom : ROM) (s : State A) (a : Fits b s) (hn : s.mem.next ≤ b) :
    Fits b (tick rom s) := by
  rcases s with ⟨is,h,x,st⟩
  obtain ⟨m,p,l⟩ := a
  change bounded b h at m
  change fits b x at p
  change operands b st at l
  change h.next ≤ b at hn
  cases is with
  | nil => exact ⟨m,p,l⟩
  | cons i is =>
    cases i with
    | root => exact ⟨m,p,p,l⟩
    | lit => exact ⟨m,p,True.intro,l⟩
    | read d =>
      cases st with
      | nil => exact ⟨m,p,l⟩
      | cons y ys => exact ⟨m,p,load_fits m d y,l.2⟩
    | pred =>
      cases st with
      | nil => exact ⟨m,p,l⟩
      | cons y ys => exact ⟨m,p,pred_fits l.1,l.2⟩
    | alu =>
      rcases st with _|⟨y,_|⟨z,ys⟩⟩
      · exact ⟨m,p,l⟩
      · exact ⟨m,p,l⟩
      · exact ⟨m,p,True.intro,l.2.2⟩
    | first =>
      cases st with
      | nil => exact ⟨m,p,l⟩
      | cons y ys => exact ⟨store_fits m l.1,p,l.2⟩
    | second =>
      cases st with
      | nil => exact ⟨m,p,l⟩
      | cons y ys => exact ⟨store_fits m l.1,p,Nat.le_trans (Nat.sub_le _ _) hn,l.2⟩
    | jump =>
      rcases st with _|⟨y,_|⟨z,ys⟩⟩
      · exact ⟨m,p,l⟩
      · exact ⟨m,l.1,True.intro⟩
      · exact ⟨m,p,l⟩
    | branch =>
      rcases st with _|⟨y,_|⟨z,ys⟩⟩
      · exact ⟨m,p,l⟩
      · exact ⟨m,p,True.intro⟩
      · exact ⟨m,p,l⟩

theorem layout_fits (v : Val A) (sv : sized b v) (m : bounded b h)
    (n : (layout h v).1.next ≤ b) :
    bounded b (layout h v).1 ∧ fits b (layout h v).2 := by
  induction v generalizing h with
  | data s => exact ⟨m,sv⟩
  | pair x y ix iy =>
    have f := (layout_ok y (layout h x).1).1.1
    rw [layout] at n ⊢
    simp only [store] at n
    obtain ⟨u,v⟩ := ix sv.1 m (by omega)
    obtain ⟨w,z⟩ := iy sv.2 u (by omega)
    exact ⟨store_fits (store_fits w v) z,by dsimp only [fits]; omega⟩

theorem sized_list {B : Type} (f : B → Val A) (ts : List B)
    (p : ∀ t ∈ ts, sized b (f t)) : sized b (pack (ts.map f)) := by
  induction ts with
  | nil => exact True.intro
  | cons t ts ih => exact ⟨p t (by simp),ih (fun x h => p x (List.mem_cons_of_mem _ h))⟩

theorem sized_input (w : Word) (r : Nat) (t : Tree A) (ht : Proper w t) (hr : r ≤ b) :
    sized b (input w r t) := by
  refine ⟨⟨sized_list _ _ (fun _ _ => True.intro),hr⟩,?_⟩
  induction w generalizing t with
  | nil =>
    rcases t with ⟨a,ts⟩
    change ts = [] at ht
    rw [raw_node,ht]
    exact ⟨True.intro,True.intro⟩
  | cons c w ih =>
    rcases t with ⟨a,ts⟩
    rw [Proper] at ht
    rw [raw_node]
    exact ⟨True.intro,sized_list _ _ (fun u h => ih _ (ht.2 u h))⟩

theorem width (w : Word) (r : Nat) (t : Tree A) (ht : Proper w t) (hr : r ≤ w.length)
    (i : Nat) (hi : i ≤ 3960 * Cost.inputSize w t) :
    let N := Cost.inputSize w t
    let x := loadInput w r t
    let s := execute x.1 x.2 i
    Fits (3962*N+4) s ∧ s.mem.next ≤ 3962*N+4 ∧ s.temp.length ≤ 55 := by
  let d := 3962 * Cost.inputSize w t + 4
  let z := loadInput w r t
  have size : z.1.next = 2*Cost.inputSize w t+4 := (input_size w r t ht).2
  have h : r ≤ d := by unfold d Cost.inputSize; omega
  have m : bounded d z.1 ∧ fits d z.2 :=
    layout_fits (input w r t) (sized_input _ _ _ ht h) (h:=blank)
      (fun _ => True.intro) (by change z.1.next ≤ d; unfold d; omega)
  have bd (j : Nat) (hj : j ≤ 3960 * Cost.inputSize w t) :
      (execute z.1 z.2 j).mem.next ≤ d := by
    have := (resources z.1 z.2 j).2
    unfold d
    omega
  refine ⟨?_,bd i hi,(resources z.1 z.2 i).1⟩
  induction i with
  | zero => exact ⟨m.1,m.2,True.intro⟩
  | succ i ih =>
    have j := Nat.le_trans (Nat.le_succ _) hi
    change Fits d (run _ (i+1) (start program .boot z.1 z.2))
    rw [run_add]
    exact preserve _ _ (ih j) (bd i j)

-- On this canonical layout the only hypotheses are the tree and cutoff
-- conditions of Proposition 10. Every state through the halt is covered.
theorem packed (w : Word) (r : Nat) (t : Tree A) (ht : Proper w t) (hr : r ≤ w.length) :
    let N := w.length + nodes w t + edges w t
    let x := loadInput w r t
    x.1.next = 2*N+4 ∧
    ∃ j ≤ 3960*N,
      (∀ i ≤ j, let u := execute x.1 x.2 i
                Fits (3962*N+4) u ∧ u.mem.next ≤ 3962*N+4 ∧ u.temp.length ≤ 55) ∧
      let s := execute x.1 x.2 j
      s.code = [] ∧ s.temp = [] ∧
      ∃ (fail : Bool) (marks : Tree (A × Bool)),
        Rep s.mem s.root (output (fail,marks)) ∧
        load s.mem false s.root = .data (.tag (.bit fail)) ∧
        (fail=false ↔ ∀ f : List A → Prop,
          QP.run (treeScope t) w true (fun xs => f (xs.take r)) →
          QP.run (treeScope t) w false (fun xs => f (xs.take r))) ∧
        (fail=true ↔ Gap (treeScope t) w (fun xs => Reads marks (xs.take r) true)) := by
  obtain ⟨rep,sz⟩ := input_size w r t ht
  obtain ⟨j,jb,out⟩ := proposition10 w r t ht hr rep
  exact ⟨sz,j,jb,fun i hi => width w r t ht hr i (Nat.le_trans hi jb),out⟩

end QP.RAM

#print axioms QP.quant_congr
#print axioms QP.mono
#print axioms QP.congrPhi
#print axioms QP.duality
#print axioms QP.allExists
#print axioms QP.allForall
#print axioms QP.run_nil
#print axioms QP.run_cons
#print axioms QP.nested_mono
#print axioms QP.run_congr
#print axioms QP.ser_zero
#print axioms QP.ser_succ
#print axioms QP.local_preservation
#print axioms QP.uniform_preservation
#print axioms QP.scenario
#print axioms QP.Open.take
#print axioms QP.closed_eval
#print axioms QP.width_bound
#print axioms QP.gap_up
#print axioms QP.gap_down
#print axioms QP.bit_eval
#print axioms QP.atZero
#print axioms QP.d_of_gap
#print axioms QP.gap_of_d
#print axioms QP.fixed_pair
#print axioms QP.closed_size
#print axioms QP.weight_pos
#print axioms QP.d_size
#print axioms QP.w_size
#print axioms QP.depth_pos
#print axioms QP.depth_start
#print axioms QP.sub1
#print axioms QP.sub2
#print axioms QP.sub3
#print axioms QP.triple_iff
#print axioms QP.agree_noC
#print axioms QP.top_case
#print axioms QP.forced_false
#print axioms QP.constants
#print axioms QP.sharpD
#print axioms QP.least_upper
#print axioms QP.down_node
#print axioms QP.force_legal
#print axioms QP.force_run
#print axioms QP.fork_run
#print axioms QP.path_cons
#print axioms QP.line_legal
#print axioms QP.line_run
#print axioms QP.deadScope
#print axioms QP.kill
#print axioms QP.switches
#print axioms QP.any_switch
#print axioms QP.clash_zero
#print axioms QP.clash
#print axioms QP.least_support
#print axioms QP.merge_cover
#print axioms QP.merge_use
#print axioms QP.hard_up
#print axioms QP.coverage
#print axioms QP.minimum
#print axioms QP.noLeft
#print axioms QP.chain_run
#print axioms QP.fits_gap
#print axioms QP.pad
#print axioms QP.Padding.sizes
#print axioms QP.Padding.play_eq
#print axioms QP.Padding.gap_eq
#print axioms QP.play_dual
#print axioms QP.fits_dual
#print axioms QP.FO.symmetry
#print axioms QP.Small.allV
#print axioms QP.Small.exV
#print axioms QP.Small.baseGap
#print axioms QP.Small.obstruction
#print axioms QP.unary_boundary
#print axioms QP.scenario_full
#print axioms QP.conditional
#print axioms QP.planning
#print axioms QP.conditioned
#print axioms QP.tailSerial
#print axioms QP.complete
#print axioms QP.reuse
#print axioms QP.deletion
#print axioms QP.constant_uniform
#print axioms QP.mnil
#print axioms QP.mcons
#print axioms QP.mm
#print axioms QP.reach_cons
#print axioms QP.sign_cons
#print axioms QP.pure_eval
#print axioms QP.canonical
#print axioms QP.easy_alt
#print axioms QP.easy_constant
#print axioms QP.lift_val
#print axioms QP.path_ok
#print axioms QP.atom_ok
#print axioms QP.translate_ok
#print axioms QP.gapFO_ok
#print axioms QP.positive
#print axioms QP.easy_def
#print axioms QP.split_neg
#print axioms QP.pullTag
#print axioms QP.q0false
#print axioms QP.q0true
#print axioms QP.q1false
#print axioms QP.q1true
#print axioms QP.q2false
#print axioms QP.q2true
#print axioms QP.q3false
#print axioms QP.q3true
#print axioms QP.q4false
#print axioms QP.q4true
#print axioms QP.q5false
#print axioms QP.q5true
#print axioms QP.q6false
#print axioms QP.q6true
#print axioms QP.q7false
#print axioms QP.q7true
#print axioms QP.q8false
#print axioms QP.q8true
#print axioms QP.q9false
#print axioms QP.q9true
#print axioms QP.q10false
#print axioms QP.q10true
#print axioms QP.q11false
#print axioms QP.q11true
#print axioms QP.q12false
#print axioms QP.q12true
#print axioms QP.q13false
#print axioms QP.q13true
#print axioms QP.q14false
#print axioms QP.q14true
#print axioms QP.reduction
#print axioms QP.hard_reduction
#print axioms QP.split_reduction
#print axioms QP.fin_enum
#print axioms QP.prod_enum
#print axioms QP.frame_enum
#print axioms QP.unroll
#print axioms QP.frame_gap
#print axioms QP.Ring.inc_eq
#print axioms QP.Ring.colors
#print axioms QP.Ring.parity
#print axioms QP.Game.Good.flip
#print axioms QP.Game.largest
#print axioms QP.Game.reply
#print axioms QP.Game.extend
#print axioms QP.Game.atoms
#print axioms QP.Game.layer
#print axioms QP.Game.transfer
#print axioms QP.Game.stepScale
#print axioms QP.Game.large
#print axioms QP.Game.matchVar
#print axioms QP.Game.compareFO
#print axioms QP.Game.initial
#print axioms QP.Game.negative
#print axioms QP.finite_boundary
#print axioms QP.foldQ_ok
#print axioms QP.Checked.row
#print axioms QP.row_ok
#print axioms QP.build_val
#print axioms QP.build_ok
#print axioms QP.compose
#print axioms QP.mark_val
#print axioms QP.mark_ok
#print axioms QP.overhead
#print axioms QP.prefix_algorithm
#print axioms QP.sat
#print axioms QP.sep_ok
#print axioms QP.test_side
#print axioms QP.pure_labels
#print axioms QP.alternatives
#print axioms QP.tmono
#print axioms QP.sep_side
#print axioms QP.scan_ok
#print axioms QP.easy_decision
#print axioms QP.bounded
#print axioms QP.below_sum
#print axioms QP.label_bound
#print axioms QP.cone_bounds
#print axioms QP.certifies
#print axioms QP.polynomial
#print axioms QP.final_value
#print axioms QP.unique_child
#print axioms QP.covered
#print axioms QP.map_inj
#print axioms QP.Gadget.proper
#print axioms QP.Gadget.realizes
#print axioms QP.Gadget.base_split
#print axioms QP.Gadget.sum_constant
#print axioms QP.Gadget.zero_total
#print axioms QP.Gadget.one_dead
#print axioms QP.Gadget.linear
#print axioms QP.dual_test
#print axioms QP.dual_bad
#print axioms QP.dual_proper
#print axioms QP.dual_nodes
#print axioms QP.Plan.exists_plan
#print axioms QP.Plan.same_val
#print axioms QP.Plan.proper
#print axioms QP.Plan.preserves
#print axioms QP.Plan.bad
#print axioms QP.Plan.linear
#print axioms QP.hard_tree
#print axioms QP.Cost.mapped
#print axioms QP.Cost.paid
#print axioms QP.Cost.scan_eq
#print axioms QP.Cost.row_eq
#print axioms QP.Cost.up_spec
#print axioms QP.Cost.down_spec
#print axioms QP.Cost.shape
#print axioms QP.Cost.solve_cost
#print axioms QP.Cost.linear_witness
#print axioms QP.Cost.prefixLegal
#print axioms QP.Cost.returned
#print axioms QP.RAM.run_add
#print axioms QP.RAM.one
#print axioms QP.RAM.chain
#print axioms QP.RAM.widen
#print axioms QP.RAM.same
#print axioms QP.RAM.later
#print axioms QP.RAM.fresh
#print axioms QP.RAM.keep
#print axioms QP.RAM.allocate
#print axioms QP.RAM.read_ok
#print axioms QP.RAM.view_ok
#print axioms QP.RAM.pred_ok
#print axioms QP.RAM.emit_ok
#print axioms QP.RAM.block_ok
#print axioms QP.RAM.simulate
#print axioms QP.RAM.step_bounds
#print axioms QP.RAM.bounds
#print axioms QP.RAM.block_bound
#print axioms QP.RAM.atLeaf
#print axioms QP.RAM.atNode
#print axioms QP.RAM.atNil
#print axioms QP.RAM.atCons
#print axioms QP.RAM.raw_node
#print axioms QP.RAM.table_node
#print axioms QP.RAM.marked_node
#print axioms QP.RAM.fold_cons
#print axioms QP.RAM.aggregate_eq
#print axioms QP.RAM.row_ok
#print axioms QP.RAM.gather_up
#print axioms QP.RAM.upward
#print axioms QP.RAM.downward
#print axioms QP.RAM.passes
#print axioms QP.RAM.layout_ok
#print axioms QP.RAM.context_words
#print axioms QP.RAM.raw_words
#print axioms QP.RAM.input_size
#print axioms QP.RAM.unique_rep
#print axioms QP.RAM.data_ok
#print axioms QP.RAM.resources
#print axioms QP.RAM.instruction_bound
#print axioms QP.RAM.valid_iff
#print axioms QP.RAM.proposition10
#print axioms QP.RAM.store_fits
#print axioms QP.RAM.load_fits
#print axioms QP.RAM.pred_fits
#print axioms QP.RAM.preserve
#print axioms QP.RAM.layout_fits
#print axioms QP.RAM.sized_list
#print axioms QP.RAM.sized_input
#print axioms QP.RAM.width
#print axioms QP.RAM.packed
