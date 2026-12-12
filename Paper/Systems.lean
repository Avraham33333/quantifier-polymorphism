import Paper.Upper
import DescriptiveComplexity.OrderWalk

/- The source has *no promise*. Non-family indices receive harmless opposite
   pairs. Empty members of the family receive unsplittable singletons.
   Every row therefore has a child, including in the one-dead-end construction. -/
namespace Verification
open FirstOrder Language Structure DescriptiveComplexity QP
set_option autoImplicit false
noncomputable section
variable {A : Type} [Language.setSystem.Structure A]
abbrev Copy (A : Type) := Bool × A
def hit (i u : A) : Prop := SSElem u ∧ SSMem u i
def normal (i u : Copy A) : Prop :=
  (¬SSFam i.2 ∧ u.2=i.2) ∨
  (SSFam i.2 ∧ ((u.1=false ∧ hit i.2 u.2) ∨
    (u.1=true ∧ u.2=i.2 ∧ ¬∃ x, hit i.2 x)))

theorem totalRow (i : Copy A) : ∃ v, normal i v := by
  by_cases m : SSFam i.2
  · by_cases h : ∃ x, hit i.2 x
    · obtain ⟨u,hu⟩ := h
      exact ⟨(false,u),.inr ⟨m,.inl ⟨rfl,hu⟩⟩⟩
    · exact ⟨(true,i.2),.inr ⟨m,.inr ⟨rfl,rfl,h⟩⟩⟩
  · exact ⟨(false,i.2),.inl ⟨m,rfl⟩⟩

theorem bothSides {B : Type} (F : QP.Rel B) (P : B → Prop) :
    Split F P ↔ ∀ i, (∃ x, F i x ∧ P x) ∧ ∃ x, F i x ∧ ¬P x := by
  simp only [Split,not_exists,Classical.not_forall, exists_prop, forall_and]

theorem splitEquiv (A : Type) [Language.setSystem.Structure A] :
    SetSplitting A ↔ ∃ P : Copy A → Prop, Split normal P := by
  constructor
  · rintro ⟨S,h⟩
    let P : Copy A → Prop := fun z => if z.1 then ¬S z.2 else S z.2
    refine ⟨P,(bothSides _ _).mpr fun i => ?_⟩
    by_cases b : SSFam i.2
    · obtain ⟨⟨x,hx,jx,px⟩,⟨y,hy,jy,py⟩⟩ := h i.2 b
      exact ⟨⟨(false,x),.inr ⟨b,.inl ⟨rfl,hx,jx⟩⟩,px⟩,
        (false,y),.inr ⟨b,.inl ⟨rfl,hy,jy⟩⟩,py⟩
    · have left : normal i (false,i.2) := .inl ⟨b,rfl⟩
      have right : normal i (true,i.2) := .inl ⟨b,rfl⟩
      by_cases p : S i.2
      · exact ⟨⟨_,left,p⟩,_,right,fun u => u p⟩
      · exact ⟨⟨_,right,p⟩,_,left,p⟩
  · rintro ⟨P,g⟩
    refine ⟨fun x => P (false,x),fun i b => ?_⟩
    obtain ⟨⟨x,hx,px⟩,⟨y,hy,py⟩⟩ := (bothSides _ _).mp g (false,i)
    have ne : ∃ z, hit i z := by
      apply Classical.byContradiction
      intro no
      have only (t : Copy A) (h : normal (false,i) t) : t = (true,i) := by
        rcases h with a|⟨_,u|u⟩
        · exact (a.1 b).elim
        · exact (no ⟨_,u.2⟩).elim
        · exact Prod.ext u.1 u.2.1
      exact py ((only x hx).trans (only y hy).symm ▸ px)
    have get (t : Copy A) (h : normal (false,i) t) : t.1=false ∧ hit i t.2 := by
      rcases h with a|⟨_,u|u⟩
      · exact (a.1 b).elim
      · exact u
      · exact (u.2.2 ne).elim
    obtain ⟨ex,ux,vx⟩ := get x hx
    obtain ⟨ey,uy,vy⟩ := get y hy
    exact ⟨⟨x.2,ux,vx,by rw [← ex]; exact px⟩, y.2,uy,vy,by rw [← ey]; exact py⟩

abbrev LS := Language.setSystem.sum Language.order
def famR : LS.Relations 1 := Sum.inl ssFam
def elemR : LS.Relations 1 := Sum.inl ssElem
def memR : LS.Relations 2 := Sum.inl ssMem
variable {I : Type}
def truth {L : Language.{0,0}} (p : Prop) : L.Formula I := by
  classical
  exact if p then ⊤ else ⊥
@[simp] theorem truthOk {L : Language.{0,0}} {B : Type} [L.Structure B]
    (p : Prop) (v : I → B) : (truth (L:=L) p).Realize v ↔ p := by
  by_cases h : p <;> simp [truth,h]

def hitF (i x : I) : LS.Formula I :=
  elemR.formula₁ (.var x) ⊓ memR.formula₂ (.var x) (.var i)
def normF (i x : I) (b : Bool) : LS.Formula I :=
  let fm := famR.formula₁ (.var i)
  let eq := (Language.Term.var (L:=LS) x).equal (.var i)
  (fm.not ⊓ eq) ⊔ (fm ⊓ ((truth (b=false) ⊓ hitF i x) ⊔
     (truth (b=true) ⊓ (eq ⊓ (one (hitF (.inl i) (.inr ()))).not))))
variable [LinearOrder A]
@[simp] theorem hit_ok (i x : I) (v : I → A) : (hitF i x).Realize v ↔ hit (v i) (v x) := by
  rw [hitF,Formula.realize_inf,Formula.realize_rel₁,Formula.realize_rel₂]
  rfl
theorem norm_ok (i x : I) (a b : Bool) (v : I → A) :
    (normF i x b).Realize v ↔ normal (a,v i) (b,v x) := by
  simp only [normF,Formula.realize_sup,Formula.realize_inf,Formula.realize_not,
    Formula.realize_rel₁,Formula.realize_equal,Language.Term.realize_var,
    truthOk,hit_ok,one_iff,Sum.elim_inl,Sum.elim_inr]
  rfl
end
end Verification
