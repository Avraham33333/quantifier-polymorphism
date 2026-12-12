import Paper.WordBounds

/- Re-state the claim at the instruction level. Neither an instrumentation
bound nor a premise about a compiler or unit costs appears in the contract. -/
namespace CheckPrefix
open QP
set_option autoImplicit false
variable {A : Type}

example (w : Word) (r : Nat) (t : Tree A) (proper : Proper w t) (cut : r ≤ w.length) :
    let x := RAM.loadInput w r t
    ∃ j ≤ 3960 * (w.length + nodes w t + edges w t),
      let s := RAM.run (RAM.tick (RAM.code RAM.program)) j
        (RAM.start RAM.program .boot x.1 x.2)
      s.code = [] ∧ s.temp = [] ∧
      ∃ (b : Bool) (y : Tree (A × Bool)),
        RAM.Rep s.mem s.root (RAM.output (b,y)) ∧
        RAM.load s.mem false s.root = .data (.tag (.bit b)) ∧
        (b=false ↔ ∀ P : List A → Prop,
          Phi (treeScope t) (w.map (mode true)) (fun xs => P (xs.take r)) →
          Phi (treeScope t) (w.map (mode false)) (fun xs => P (xs.take r))) ∧
        (b=true ↔
          Phi (treeScope t) (w.map (mode true)) (fun xs => Reads y (xs.take r) true) ∧
          ¬ Phi (treeScope t) (w.map (mode false)) (fun xs => Reads y (xs.take r) true)) := by
  obtain ⟨_,j,bj,_,done⟩ := RAM.packed w r t proper cut
  exact ⟨j,bj,done⟩

#check RAM.instruction_bound
#check RAM.width
#check RAM.proposition10
#check RAM.packed
#print axioms RAM.packed
end CheckPrefix
