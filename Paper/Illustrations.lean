module
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
namespace Illustrations
open Set
set_option autoImplicit false

abbrev interval := Icc (0 : ℝ) 1

theorem intermediate (f : ℝ → ℝ) (h : ContinuousOn f interval)
    (a : ℝ) (ha : a ∈ interval) (b : ℝ) (hb : b ∈ interval)
    (c : ℝ) (hc : c ∈ uIcc (f a) (f b)) :
    ∃ t ∈ interval, f t=c ∧ min a b ≤ t ∧ t ≤ max a b := by
  have s := ordConnected_Icc.uIcc_subset ha hb
  obtain ⟨t,k,e⟩ := intermediate_value_uIcc (h.mono s) hc
  exact ⟨t,s k,e,k⟩

theorem extremes (f : ℝ → ℝ) (h : ContinuousOn f interval) :
    ∃ a ∈ interval, ∃ b ∈ interval, ∃ _c ∈ uIcc (f a) (f b),
      ∀ t ∈ interval, f a ≤ f t ∧ f t ≤ f b := by
  have n : interval.Nonempty := nonempty_Icc.mpr zero_le_one
  obtain ⟨a,s,lo⟩ := isCompact_Icc.exists_isMinOn n h
  obtain ⟨b,t,hi⟩ := isCompact_Icc.exists_isMaxOn n h
  exact ⟨a,s,b,t,f a,left_mem_uIcc,fun _ g => ⟨lo g,hi g⟩⟩
end Illustrations
