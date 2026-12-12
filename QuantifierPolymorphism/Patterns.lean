import QuantifierPolymorphism.Depth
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
