import Paper.Decode
namespace Verification
open FirstOrder Language Structure DescriptiveComplexity QP
set_option autoImplicit false
noncomputable section
variable {A I : Type}

open QP.Role QP.Gadget
theorem threshold : Hard [E,U,E,C] ∧ ¬ Hard [E,U,C] ∧
    (∀ w, Hard w → 4 ≤ w.length) := ⟨by decide,by decide,minimum⟩

/-- Each hard word has actual finite trees on both sides, with sibling labels
    distinct. The two source families have one edge of size two or one. -/
theorem bothAnswers (w : Word) (h : Hard w) :
    (∃ t : QP.Tree (Label Bool), Proper w t ∧ Bad w t) ∧
    (∃ t : QP.Tree (Label Bool), Proper w t ∧ ¬Bad w t) := by
  obtain ⟨k,p,f⟩ := hard_tree w h
  obtain ⟨a,_,g⟩ := f Bool [ [false,true] ] (by simp [Well])
  obtain ⟨b,_,l⟩ := f Bool [ [false] ] (by simp [Well])
  exact ⟨⟨_,a,g.mpr ⟨id,by simp [Splits]⟩⟩,_,b,fun n => by
    obtain ⟨v,j⟩ := l.mp n
    simp [Splits] at j⟩

@[instance_reducible] def sample (pair : Bool) : Language.setSystem.Structure Bool where
  RelMap {n} R v := match n,R with
    | _,.fam => v 0=false
    | _,.elem => True
    | _,.mem => v 0=false ∨ pair=true
    | _,.marked => False

theorem sample_correct (b : Bool) :
    let := sample b
    SetSplitting Bool ↔ b=true := by
  let := sample b
  constructor
  · rintro ⟨p,g⟩
    obtain ⟨⟨u,_,hu,pu⟩,v,_,hv,pv⟩ := g false rfl
    change u=false ∨ b=true at hu
    change v=false ∨ b=true at hv
    rcases hu with rfl|a
    · rcases hv with rfl|a
      · exact (pv pu).elim
      · exact a
    · exact a
  · rintro rfl
    exact ⟨(·=false),fun _ _ => ⟨⟨false,trivial,.inl rfl,rfl⟩,true,trivial,.inr rfl,by decide⟩⟩

/-- The very same interpreted outputs used in the restricted hardness proof
    exist and yield both possible answers. -/
theorem promised_examples (b : Bool) :
    let := sample b
    let T := Image (base .first) (steps .first) Bool
    oneStop T ∧ (Counter (base .first) T ↔ b=true) := by
  let := sample b
  let L := steps .first
  let w := base .first
  obtain ⟨a,h⟩ := least Bool
  let x := pack L (origin L (false,a))
  let p : PathTable L Bool := constAt 0 x
  have g : QTMark x := (net_mark _ _ a h).mpr rfl
  have e : SetSplitting Bool ↔ Counter w ((net L).Map Bool) :=
    (firstReduction w L firstEncodes).correct Bool
  refine ⟨⟨tree_output w L Bool,p,(marked p).mpr ⟨rfl,g,fun _ => rfl⟩,?_⟩,
    (inflate_iff w ((net L).Map Bool)).symm.trans (e.symm.trans (sample_correct b))⟩
  exact sendsStops p ⟨fun _ _ => rfl,rfl⟩ L rfl true (sole normal (false,a) totalRow)
end
end Verification

namespace Illustrations
open QP
/-- Example 3. The same complete assignments can have different mixed readings. -/
def early : Scope Bool := fun p x => p=[] → x=false
def late : Scope Bool := fun p _ => ∀ y, p=[y] → y=false

theorem placement :
    (∀ p, p.length=2 → (Legal early p ↔ Legal late p)) ∧
    Phi early [true,false] (constP True) ∧ ¬Phi late [true,false] (constP True) := by
  refine ⟨?_,fun _ _ => ⟨false,by simp [down,early],trivial⟩,?_⟩
  · rintro (_|⟨x,(_|⟨y,z⟩)⟩) h
    · cases h
    · cases h
    · have ez : z=[] := by simpa using h
      simp [ez,Legal,early,late,down]
  · intro h
    obtain ⟨y,e,_⟩ := h true (by simp [late])
    exact Bool.noConfusion (e true rfl)

end Illustrations
