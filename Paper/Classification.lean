import Paper.Unroll
namespace Verification
open FirstOrder Language Structure DescriptiveComplexity QP
set_option autoImplicit false
noncomputable section
variable {A I : Type}

abbrev TableProblem := DecisionProblem Language.qpTree
abbrev Condition := (A : Type) → [Language.qpTree.Structure A] → Prop

/-- Every total decision problem agreeing on the promised inputs is hard.
    Membership is claimed only for our specific total extension. -/
def HardOn (w : Word) (good : Condition) :=
  ∀ Q : TableProblem, (∀ (A : Type) [Language.qpTree.Structure A] [Finite A] [Nonempty A],
    good A → (Q A ↔ ¬Counter w A)) → coNP.Hard Q

abbrev Image (w : Word) (ls : List Stage) (A : Type) :=
  Hist w.length ((net ls).Map A)
theorem tree_output (w : Word) (ls : List Stage) (A : Type)
    [Language.setSystem.Structure A] [LinearOrder A] [Finite A] [Nonempty A] :
    Explicit w.length (Image w ls A) := by
  obtain ⟨a,h⟩ := least A
  apply explicit (pack ls (origin ls (false,a)))
  intro x
  exact (net_mark ls x a h).trans ⟨fun e => (bij ls).injective e, by rintro rfl; rfl⟩

theorem transfer (w : Word) (ls : List Stage) (r : Encodes w ls) (good : Condition)
    (shape : ∀ (A : Type) [Language.setSystem.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
      good (Image w ls A)) : HardOn w good := by
  intro Q hQ
  have red : SetSplittingᶜ ≤ᶠᵒ[≤] Q := by
    refine { Tag := Ix w.length × (Ix w.length → K ls)
             dim := (w.length+1)*1
             toInterpretation := (inflate w.length).comp (net ls)
             correct := ?_ }
    intro A _ _ _ _
    have : Finite ((net ls).Map A) := (net ls).map_finite A
    have : Nonempty ((net ls).Map A) := (net ls).map_nonempty A
    have : Finite (Image w ls A) := (inflate w.length).map_finite _
    have : Nonempty (Image w ls A) := (inflate w.length).map_nonempty _
    have e : SetSplitting A ↔ Counter w ((net ls).Map A) := (firstReduction w ls r).correct A
    exact ((not_congr (e.trans (inflate_iff w _))).trans (hQ _ (shape A)).symm).trans
      (Q.iso_invariant ((inflate w.length).compLEquiv (net ls) A)).symm
  exact @ComplexityClass.hard_of_orderedReduction coNP Language.setSystem Language.qpTree _ _ SetSplittingᶜ Q red (dual_complete SetSplitting setSplitting_NP_complete).2

theorem hardOnTrees (w : Word) (h : Hard w) : HardOn w (Explicit w.length) := by
  obtain ⟨ls,l,r⟩ := split_reduction w h
  exact transfer w ls ⟨l,r⟩ _ (tree_output w ls)

theorem inCoNP (w : Word) : validity w ∈ coNP := (compl_mem_coNP_iff _).mpr (inNP w)

theorem classification (w : Word) :
    (Hard w → coNP.Complete (validity w) ∧ HardOn w (Explicit w.length) ∧ 4 ≤ w.length) ∧
    (¬Hard w → validity w ∈ PTIME) := by
  refine ⟨fun h => ?_,easy w⟩
  have t := hardOnTrees w h
  exact ⟨⟨inCoNP w,t _ (fun _ _ _ _ _ => Iff.rfl)⟩,t,minimum w h⟩
end
end Verification
