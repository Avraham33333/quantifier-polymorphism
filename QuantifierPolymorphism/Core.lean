import Std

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
