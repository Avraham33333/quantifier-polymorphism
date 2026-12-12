import Paper

/- Additional checks use the quantifier order in the manuscript.
   These are consistency tests prepared alongside the proofs. -/
open QP QP.Role FirstOrder DescriptiveComplexity Verification
set_option autoImplicit false

-- Theorem 5 selects formulas before quantifying over structures.
example (L : Language.{0,0}) (g : GuardLanguage.Guards L)
    (w : Word) (r : Nat) (hr : r ≤ w.length) :
    ∃ (d : L.Sentence) (f : L.Formula (Fin r)),
    ∀ (A : Type) [L.Structure A] [Nonempty A],
      let G := GuardLanguage.scope (A:=A) g []
      ((∃ p : List A → Prop, Gap G w (fun h => p (h.take r))) ↔ Language.Sentence.Realize A d) ∧
      (Language.Sentence.Realize A d ↔ Gap G w (GuardLanguage.target f)) := by
  obtain ⟨d,f,h⟩ := GuardLanguage.uniformFO g w r hr
  exact ⟨d,f,fun A _ _ => h A⟩

-- The evaluator instrument is an intermediate bound for Proposition 10.
example {A : Type} (w : Word) (r : Nat) (t : QP.Tree A) (ht : Proper w t) (hr : r ≤ w.length) :
    let z := Cost.algorithm w r t
    z.ticks ≤ 12*(w.length+nodes w t+edges w t) ∧
    (z.val.1=true ↔ ∃ p : List A → Prop, Gap (treeScope t) w (fun xs => p (xs.take r))) ∧
    (z.val.1=true ↔ Gap (treeScope t) w (fun xs => Reads z.val.2 (xs.take r) true)) :=
  Cost.returned r (covered ht) hr

-- Proposition 10. The clock now counts executions of the ROM instructions
-- on every initial heap representing the supplied tree, word and cutoff.
example {A : Type} (w : Word) (r : Nat) (t : QP.Tree A) (ht : Proper w t) (hr : r ≤ w.length)
    (m : RAM.Heap A) (a : RAM.Slot A) (ok : RAM.Rep m a (RAM.input w r t)) :
    ∃ j ≤ 3960*(w.length+nodes w t+edges w t),
      let s := RAM.execute m a j
      s.code = [] ∧ s.temp = [] ∧
      ∃ (b : Bool) (y : QP.Tree (A × Bool)),
        RAM.Rep s.mem s.root (RAM.output (b,y)) ∧
        RAM.load s.mem false s.root = .data (.tag (.bit b)) ∧
        (b=false ↔ ∀ P : List A → Prop,
          QP.run (treeScope t) w true (fun xs => P (xs.take r)) →
          QP.run (treeScope t) w false (fun xs => P (xs.take r))) ∧
        (b=true ↔ Gap (treeScope t) w (fun xs => Reads y (xs.take r) true)) :=
  RAM.proposition10 w r t ht hr ok

-- Theorem 11, including the promise and the easy branch.
example (w : Word) (ne : w ≠ []) :
    let hard := 0 < depth w ∧ ([U,E].Sublist w ∨ [C,E].Sublist w) ∧
      ([E,U].Sublist w ∨ [C,U].Sublist w)
    (hard → coNP.Complete (validity w) ∧ HardOn w (Explicit w.length)) ∧
    (¬hard → validity w ∈ PTIME) := finalValues.1 w ne

example : HardOn [E,U,E,C] oneStop := finalValues.2.2.2

-- Test the restricted promise on yes and no instances.
example (b : Bool) :
    let := sample b
    let T := Image (base .first) (steps .first) Bool
    ∃ t : QP.Tree T, Proper [E,U,E,C] t ∧ deadEnds [E,U,E,C] t=1 ∧
      (Bad [E,U,E,C] t ↔ b=true) := by
  let := sample b
  have : Finite ((net (steps .first)).Map Bool) := (net (steps .first)).map_finite Bool
  have : Finite (Image (base .first) (steps .first) Bool) := (inflate (base .first).length).map_finite ((net (steps .first)).Map Bool)
  have k := promised_examples b
  obtain ⟨t,h,d,g⟩ := decoded_one k.1
  exact ⟨t,h,d,g.symm.trans k.2⟩
