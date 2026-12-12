import QuantifierPolymorphism.Patterns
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
