import Paper
/- A direct check of the final mathematical statements. In this file
   both the verifier and the transducer are specified by their runs.
   No list algorithm, compilation hypothesis or intermediate class is
   an assumption of the classification. -/
namespace EndToEnd
open BitModel ClassicalTM QP.Role
set_option autoImplicit false

def hasVerifier (L : Lang) :=
  ∃ (V : Machine) (p q : Nat → Nat), Bound p ∧ Bound q ∧
    (∀ x c : Bits, c.length ≤ q x.length →
       V.halt (V.run (V.initial x c) (p x.length)).1=true) ∧
    ∀ x, L x ↔ ∃ c : Bits, c.length ≤ q x.length ∧
       V.yes (V.run (V.initial x c) (p x.length))

def reduces (L R : Lang) :=
  ∃ f : Bits → Bits,
    (∃ (M : Machine) (p : Nat → Nat), Bound p ∧
      ∀ x, M.output (M.run (M.initial x []) (p x.length)) (f x)) ∧
    ∀ x, L x ↔ R (f x)

def difficult (R : Lang) :=
  ∀ L : Lang, hasVerifier (fun s => ¬ L s) → reduces L R

def pattern (w : QP.Word) := 0 < QP.depth w ∧
  ([U,E].Sublist w ∨ [C,E].Sublist w) ∧ ([E,U].Sublist w ∨ [C,U].Sublist w)
def valid (w : QP.Word) (s : Bits) :=
  ∃ t, QP.Proper w t ∧ write w t=s ∧ ¬∃ P, QP.separates w t P=true

example (w : QP.Word) (n : w ≠ []) (h : pattern w) :
    hasVerifier (fun s => ¬valid w s) ∧ difficult (valid w) :=
  (ClassicalTM.theorem11.1 w n).1 h

example (w : QP.Word) (n : w ≠ []) (h : ¬pattern w) :
    ∃ (D : Machine) (p : Nat → Nat), Bound p ∧ ∀ s,
      D.halt (D.run (D.initial s []) (p s.length)).1 = true ∧
      (valid w s ↔ D.yes (D.run (D.initial s []) (p s.length))) :=
  (ClassicalTM.theorem11.1 w n).2 h

example : (∀ w, pattern w → 4 ≤ w.length) ∧ pattern [E,U,E,C] :=
  ⟨ClassicalTM.theorem11.2.1,ClassicalTM.theorem11.2.2.1⟩
example (R : Lang) (h : ∀ s, checked [E,U,E,C] s=true ∧
    QP.deadEnds [E,U,E,C] (parse [E,U,E,C] s)=1 → (R s ↔ valid [E,U,E,C] s)) :
    difficult R := ClassicalTM.theorem11.2.2.2 R h
example : hasVerifier splitLang ∧ ∀ L, hasVerifier L → reduces L splitLang :=
  ClassicalTM.splitting_complete
example (w : QP.Word) (n : w≠[]) :
    (∃ (M : Machine) (p : Nat → Nat), Bound p ∧
      ∀ x, M.output (M.run (M.initial x []) (p x.length)) (Graph.toGraph w x)) ∧
    (∃ (M : Machine) (p : Nat → Nat), Bound p ∧
      ∀ x, M.output (M.run (M.initial x []) (p x.length)) (Graph.toTree w x)) :=
  ⟨(ClassicalTM.representations w n).1,(ClassicalTM.representations w n).2.1⟩
end EndToEnd

#print ClassicalTM.Machine
#print ClassicalTM.Machine.step
#print ClassicalTM.NP
#print ClassicalTM.Computes
#check ClassicalTM.theorem11
#check ClassicalTM.representations
#check ClassicalTM.splitting_complete
#check ClassicalTM.lengths_equivalent
#check ClassicalTM.certificate_equivalence
#check ClassicalTM.tape_reduction
#check ClassicalTM.outcomes
#check ClassicalTM.promised_both
