import QuantifierPolymorphism.Chains
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false

namespace Small
abbrev V := Option Bool
inductive Label where | idle | pick | scen | answer
open Label
def R : Label → Rel V
  | idle, x, y => y=x
  | pick, _, _ => True
  | scen, x, s => if x=none then s≠none else s=x ∨ s=none
  | answer, s, y => s≠none ∧ y=s
def swap : V → V := Option.map (!·)
def stages := [pick,scen,answer]
theorem allV (P : V → Prop) :
    (∀ x, P x) ↔ P none ∧ P (some false) ∧ P (some true) := by
  constructor
  · exact fun h => ⟨h _,h _,h _⟩
  · rintro ⟨a,b,c⟩ (_|(_|_)) <;> assumption
theorem exV (P : V → Prop) :
    (∃ x, P x) ↔ P none ∨ P (some false) ∨ P (some true) := by
  rw [← Classical.not_forall_not,allV]; grind
theorem baseGap (P : V → Prop) :
    Fits R stages [E,U,C] none P ↔ ¬(P (some false) ↔ P (some true)) := by
  simp [Fits,play,mode,quant,stages,allV,exV,R]
  <;> grind
theorem obstruction (w : Word) (h : Triple w) :
    ∃ ls : List Label, ls.length=w.length ∧ (∃ P, Fits R ls w none P) ∧
    ∀ f : FO Label, ¬ Fits R ls w none (fun y => f.eval (fun _ => True) R none (fun _ => y)) := by
  have h0 : ∃ v : Word, v.Sublist w ∧ v.length=3 ∧
      ∀ P, Fits R stages v none P ↔ ¬(P (some false) ↔ P (some true)) := by
    rcases h with h|h
    · exact ⟨_,h,rfl,baseGap⟩
    · refine ⟨_,h,rfl,fun P => ?_⟩
      change Fits R stages ([E,U,C].map flip) none P ↔ _
      rw [fits_dual,baseGap]; grind
  obtain ⟨v,sub,n,hv⟩ := h0
  obtain ⟨ls,p⟩ := pad idle stages sub n.symm
  have he := fun P => (p.gap_eq R (fun _ _ => Iff.rfl) none P).trans (hv P)
  refine ⟨ls,p.sizes.1,⟨(· = some true),(he _).mpr (by simp)⟩,fun f g => ?_⟩
  apply (he _).mp g
  exact FO.symmetry R none swap (by rintro (_|(_|_)) <;> rfl) rfl
    (by rintro (_|_|_|_) (_|(_|_)) (_|(_|_)) <;> simp [R,swap]) f (fun _ => some true)
end Small

def UnaryDef (w : Word) :=
  ∀ (A L : Type) (R : L → Rel A) (ls : List L) (x : A), ls.length=w.length →
    (∃ P, Fits R ls w x P) → ∃ f : FO L,
      Fits R ls w x (fun y => f.eval (fun _ => True) R x (fun _ => y))

theorem unary_boundary (w : Word) : UnaryDef w ↔ depth w = 0 := by
  rw [← Nat.le_zero,← Nat.not_lt,depth_pos]
  constructor
  · intro u h
    obtain ⟨ls,n,g,hf⟩ := Small.obstruction w h
    obtain ⟨f,h⟩ := u _ _ _ _ _ n g
    exact hf f h
  · rintro h A L R ls x n ⟨P,g⟩
    rcases constants h ((fits_gap _ _ _ _ _ n).mp g) with a|a
    · refine ⟨.eq .point .point,(fits_gap _ _ _ _ _ n).mpr ?_⟩
      simp only [FO.eval,Term.val,eq_self]; exact a
    · refine ⟨.neg (.eq .point .point),(fits_gap _ _ _ _ _ n).mpr ?_⟩
      simp only [FO.eval,Term.val,eq_self,not_true_eq_false]; exact a
end QP
