import Paper.Control
import Paper.Bits

/- Deterministic multitape Turing machines. Each tape has cells indexed
   by the integers. There is one head per tape. The finite transition table
   performs one simultaneous read, write and unit move per tape. -/
namespace ClassicalTM
open BitModel
set_option autoImplicit false
inductive Move where | left | stay | right
deriving DecidableEq
def Move.toInt : Move → Int
  | .left => -1
  | .stay => 0
  | .right => 1
structure Tape (A : Type) where
  pos : Int
  atCell : Int → A
def Tape.head {A} (t : Tape A) := t.atCell t.pos
def Tape.write {A} (t : Tape A) (a : A) (d : Move) : Tape A :=
  ⟨t.pos+d.toInt,fun j => if j=t.pos then a else t.atCell j⟩

structure Machine where
  Q : Type
  I : Type
  Γ : Type
  states : Fintype Q
  tapes : Fintype I
  alphabet : Fintype Γ
  main : I
  aux : I
  distinct : main ≠ aux
  symbols : Option Bool → Γ
  unique : Function.Injective symbols
  beginQ : Q
  halt : Q → Bool
  accepts : Q → (I → Γ) → Bool
  transition : Q → (I → Γ) → Q × (I → Γ) × (I → Move)
attribute [instance] Machine.states Machine.tapes Machine.alphabet

namespace Machine
variable (M : Machine)
abbrev Data := M.I → Tape M.Γ
abbrev Config := M.Q × M.Data
abbrev Readout := M.Q × (M.I → M.Γ)
def observe (t : M.Data) (i : M.I) := (t i).head
def action (o : M.Readout) : M.Q × (M.I → M.Γ) × (M.I → Move) :=
  if M.halt o.1 then (o.1,o.2,fun _ => .stay) else M.transition o.1 o.2
def step (c : M.Config) : M.Config :=
  let a := M.action (c.1, M.observe c.2)
  (a.1,fun i => (c.2 i).write (a.2.1 i) (a.2.2 i))
def run (c : M.Config) : Nat → M.Config
  | 0 => c
  | n+1 => M.step (run c n)
theorem run_add (c : M.Config) (n k : Nat) :
    M.run c (n+k) = M.run (M.run c n) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg M.step ih
theorem absorbing (c : M.Config) (h : M.halt c.1=true) (n : Nat) : M.run c n = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,ih]
    unfold step action
    simp only [h,ite_true]
    congr 1
    funext i
    have keep (t : Tape M.Γ) : t.write t.head .stay=t := by
      cases t with
      | mk j f =>
        simp [Tape.write,Tape.head,Move.toInt]
        funext a
        split <;>simp_all
    exact keep _

def value (x : Bits) (j : Int) : Option Bool := if j<0 then none else x[j.toNat]?
noncomputable def inputAt (x y : Bits) (i : M.I) (j : Int) : M.Γ := by
  classical
  exact M.symbols (if i=M.main then value x j else if i=M.aux then value y j else none)
noncomputable def initial (x y : Bits) : M.Config := (M.beginQ,fun i => ⟨0,M.inputAt x y i⟩)
def yes (c : M.Config) := M.halt c.1=true ∧ M.accepts c.1 (M.observe c.2)=true
def output (c : M.Config) (y : Bits) :=
  M.halt c.1=true ∧ ∀ n : Nat, n ≤ y.length →
    (c.2 M.main).atCell ((c.2 M.main).pos+n) = M.symbols y[n]?
end Machine

/-- Inputs occupy separate tapes starting at cell zero. A transducer halts
with the output at its main head, followed immediately by a blank. -/
def Computes (f : Bits → Bits) : Prop := ∃ (M : Machine) (p : Nat → Nat), Bound p ∧
  ∀ x, M.output (M.run (M.initial x []) (p x.length)) (f x)

def Karp (A B : Lang) : Prop := ∃ f, Computes f ∧ ∀ x, A x ↔ B (f x)
def P (L : Lang) : Prop := ∃ (M : Machine) (p : Nat → Nat), Bound p ∧
  ∀ x, let c := M.run (M.initial x []) (p x.length)
       M.halt c.1=true ∧ (L x ↔ M.yes c)

/-- Certificate definition of NP, with an exact polynomial certificate
length and a polynomial deadline independent of the certificate contents. -/
def Exact (L : Lang) : Prop := ∃ (M : Machine) (p q : Nat → Nat), Bound p ∧ Bound q ∧
  (∀ x y : Bits, y.length=q x.length → M.halt (M.run (M.initial x y) (p x.length)).1=true) ∧
  ∀ x, L x ↔ ∃ y : Bits, y.length=q x.length ∧ M.yes (M.run (M.initial x y) (p x.length))

/-- NP with witnesses of all lengths up to the polynomial bound. -/
def NP (L : Lang) : Prop := ∃ (M : Machine) (p q : Nat → Nat), Bound p ∧ Bound q ∧
  (∀ x y : Bits, y.length≤q x.length → M.halt (M.run (M.initial x y) (p x.length)).1=true) ∧
  ∀ x, L x ↔ ∃ y : Bits, y.length≤q x.length ∧ M.yes (M.run (M.initial x y) (p x.length))
def coNP (L : Lang) := NP (fun x => ¬L x)
def hard (R : Lang) := ∀ L, coNP L → Karp L R
def complete (R : Lang) := coNP R ∧ hard R
end ClassicalTM
