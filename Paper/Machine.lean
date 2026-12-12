import DescriptiveComplexity.Problems.Machine
import Paper.Examples
namespace Verification
open FirstOrder Language Structure DescriptiveComplexity QP
set_option autoImplicit false
noncomputable section
variable {A I : Type}

open QP.Role
/-- Restate the three tests without the name Hard. A changed position C is
    universal on the left and existential on the right. -/
def tests (w : Word) :=
  0 < depth w ∧ ([U,E].Sublist w ∨ [C,E].Sublist w) ∧
    ([E,U].Sublist w ∨ [C,U].Sublist w)

theorem matchTests (w : Word) : tests w ↔ Hard w := by
  simp only [tests,depth_pos,Hard,LAlt,RAlt]

/-- All clauses of Theorem 11 in the finite relational encoding. Hardness
    applies to any total problem agreeing on the indicated tree promise. -/
theorem finalValues :
    (∀ w : Word, w ≠ [] →
      (tests w → coNP.Complete (validity w) ∧ HardOn w (Explicit w.length)) ∧
      (¬ tests w → validity w ∈ PTIME)) ∧
    (∀ w, tests w → 4 ≤ w.length) ∧
    tests [E,U,E,C] ∧ HardOn [E,U,E,C] oneStop := by
  refine ⟨fun w _ => ?_, fun w t => minimum w ((matchTests _).mp t),
    (matchTests _).mpr threshold.1, hardness_one_stop⟩
  rw [matchTests]
  exact ⟨fun h => ⟨((classification w).1 h).1,hardOnTrees w h⟩,easy w⟩

/-- Machine formulation. NTMAccept and DTMAccept are bounded acceptance
    problems. The machine and a unary budget belong to each output instance.
    No capture hypotheses for a separate string encoding enter this result. -/
theorem machineBounds (w : Word) :
    Nonempty (failure w ≤ᶠᵒ[≤] NTMAccept) ∧
    (¬tests w → Nonempty (validity w ≤ᶠᵒ[≤] DTMAccept)) ∧
    (tests w → Nonempty (NTMAcceptᶜ ≤ʳᶠᵒ[≤] validity w)) := by
  refine ⟨(mem_NP_iff_le_ntmAccept (failure w)).mp (inNP w),fun h =>
    (mem_PTIME_iff_le_dtmAccept (validity w)).mp (easy w (mt (matchTests _).mpr h)),?_⟩
  intro t
  have h : coNP.Hard (validity w) := ((Verification.classification w).1 ((matchTests w).mp t)).1.2
  have n : NTMAcceptᶜ ∈ coNP := (compl_mem_coNP_iff NTMAccept).mpr ntmAccept_mem_NP
  exact (hard_piP_succ_iff 0 (validity w)).mp h NTMAcceptᶜ n
end
end Verification
