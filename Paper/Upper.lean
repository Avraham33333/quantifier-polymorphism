import Paper.Logic
namespace Verification
open FirstOrder Language Structure DescriptiveComplexity QP
set_option autoImplicit false
noncomputable section
abbrev LTG := Language.qpTree.sum Language.order

def orderedArc : LTG.Relations 2 := Sum.inl qtArc
def orderedMark : LTG.Relations 1 := Sum.inl qtMark

def forbidden (f : QP.Sentence) : LTG.Formula (Fin 0) :=
  one ((Language.Relations.formula₁ (L:=LTG) orderedMark (.var (.inr ()))) ⊓
    (code (L:=LTG) orderedArc f (.inr ()) (fun _ => .inr ())).not)

theorem forbidden_iff (w : Word) (f : QP.Sentence)
    (h : ∀ (A : Type) (R : Rel A) (o : A) (a : Nat → A), models R o f a ↔ Valid R w o)
    (A : Type) [Language.qpTree.Structure A] [LinearOrder A] (v : Fin 0 → A) :
    (forbidden f).Realize v ↔ Counter w A := by
  rw [forbidden,one_iff,Counter]
  refine exists_congr fun x => ?_
  rw [Formula.realize_inf,Formula.realize_not,code_iff,h,Formula.realize_rel₁,Language.Term.realize_var]
  rfl

def prohibit (f : QP.Sentence) : HornClause LTG paint 0 := ⟨forbidden f,[],none⟩

/-- The easy cases have a first-order definition. A Horn program with one
    goal and an empty body checks that its counterexample guard is false. -/
theorem easy (w : Word) (h : ¬Hard w) : validity w ∈ PTIME := by
  obtain ⟨f,hf⟩ := positive w h
  refine ⟨paint,0,[prohibit f],?_⟩
  intro A _ _ _ _
  have e (ρ : paint.Assignment A) :
      HornProgram.Holds [prohibit f] ρ ↔ ¬ Counter w A := by
    simp only [HornProgram.Holds,List.mem_singleton,forall_eq,HornClause.Holds,
      prohibit,forbidden_iff w f hf,HornClause.HeadHolds,List.not_mem_nil,
      false_implies,implies_true, and_true,Option.elim, imp_false]
    exact ⟨fun z => z Fin.elim0,fun a _ => a⟩
  exact ⟨fun a => ⟨fun _ _ => False,(e _).mpr a⟩,fun ⟨_,t⟩ => (e _).mp t⟩

variable {L L' : Language.{0,0}} [L.IsRelational] [L'.IsRelational]
def complement {P : DecisionProblem L} {Q : DecisionProblem L'}
    (f : P ≤ʳᶠᵒ[≤] Q) : Pᶜ ≤ʳᶠᵒ[≤] Qᶜ :=
  letI := f.tagFinite
  { Tag := f.Tag
    dim := f.dim
    toRelInterpretation := f.toRelInterpretation
    dom_nonempty := f.dom_nonempty
    correct := fun A _ _ _ _ => not_congr (f.correct A) }

theorem dual_complete (P : DecisionProblem L) (h : NP.Complete P) : coNP.Complete Pᶜ := by
  refine ⟨(compl_mem_coNP_iff P).mpr h.1, (hard_piP_succ_iff 0 _).mpr ?_⟩
  intro K _ Q hQ
  have hm : Qᶜ ∈ NP := (mem_piP_iff 1 Q).mp hQ
  obtain ⟨r⟩ := (hard_sigmaP_succ_iff 0 P).mp h.2 Qᶜ hm
  have u := complement r
  rw [DecisionProblem.compl_compl] at u
  exact ⟨u⟩
end
end Verification
