import DescriptiveComplexity.Problems.SetSplitting
import DescriptiveComplexity.Block
import DescriptiveComplexity.Vocabulary
import QuantifierPolymorphism

/- Finite incidence records. An internal node has its own id. Equal final
   values share an id. The failure predicate is total even on other graphs.
   Hardness below is proved for *every* extension from explicit trees. -/
namespace FirstOrder.Language
fo_language qpTree with qt where
  mark : 1
  arc : 2
end FirstOrder.Language
namespace Verification
open FirstOrder Language Structure DescriptiveComplexity
open QP
set_option autoImplicit false
fo_predicates Language.qpTree qt
fo_block paint over Language.qpTree qt into painted with pc where
  red : 1
noncomputable section
variable {A B : Type} {L : Language.{0,0}} {ι : Type}

def one (φ : L.Formula (ι ⊕ Unit)) : L.Formula ι := Formula.iExs Unit φ
@[simp] theorem one_iff [L.Structure A] (v : ι → A) (φ : L.Formula (ι ⊕ Unit)) :
    (one φ).Realize v ↔ ∃ x, φ.Realize (Sum.elim v (fun _ => x)) := by
  rw [one,Formula.realize_iExs]
  exact ⟨fun ⟨g,h⟩ => ⟨g (),h⟩,fun ⟨a,h⟩ => ⟨fun _ => a,h⟩⟩

def read (i : ι) (a : Nat → ι) : QP.Term → ι
  | .var n => a n
  | .point => i

def code (R : L.Relations 2) : (f : QP.Sentence) → {β : Type} → β → (Nat → β) → L.Formula β
  | .eq u v, _, i, a => (Language.Term.var (read i a u)).equal (.var (read i a v))
  | .rel _ u v, _, i, a => R.formula₂ (.var (read i a u)) (.var (read i a v))
  | .neg f, _, i, a => (code R f i a).not
  | .and f g, _, i, a => code R f i a ⊓ code R g i a
  | .ex f, _, i, a => one (code R f (.inl i) (QP.push (Sum.inl ∘ a) (.inr ())))

theorem readVal {X : Type} (v : ι → X) (i : ι) (a : Nat → ι) (t : QP.Term) :
    v (read i a t) = t.val (v i) (v ∘ a) := by cases t <;> rfl

theorem code_iff [L.Structure A] (R : L.Relations 2) (f : QP.Sentence)
    (v : ι → A) (i : ι) (a : Nat → ι) :
    (code R f i a).Realize v ↔ models (fun x y => RelMap R ![x,y]) (v i) f (v ∘ a) := by
  induction f generalizing ι with
  | eq => simp only [code,Formula.realize_equal,Language.Term.realize_var,readVal v,models,FO.eval]
  | rel => simp only [code,Formula.realize_rel₂,Language.Term.realize_var,readVal v,models,FO.eval]
  | neg f ih => exact not_congr (ih v i a)
  | and f g h k =>
    rw [code,Formula.realize_inf]
    exact and_congr (h v i a) (k v i a)
  | ex f ih =>
    rw [code,one_iff]
    change _ ↔ ∃ x, True ∧ models _ _ f (QP.push (v ∘ a) x)
    simp only [true_and]
    apply exists_congr
    intro x
    rw [ih]
    have e : Sum.elim v (fun _ : Unit => x) ∘ QP.push (Sum.inl ∘ a) (Sum.inr ()) =
        QP.push (v ∘ a) x := by funext n; cases n <;> rfl
    rw [e]; rfl

def query (R : L.Relations 2) (P : L.Relations 1) (b : Bool) :
    Word → {β : Type} → β → L.Formula β
  | [], _, i => P.formula₁ (.var i)
  | c::w, _, i =>
    let edge := R.formula₂ (.var (Sum.inl i)) (.var (.inr ()))
    let f := query R P b w (.inr ())
    if mode b c then (one (edge ⊓ f.not)).not else one (edge ⊓ f)

theorem query_iff [L.Structure A] (R : L.Relations 2) (P : L.Relations 1)
    (b : Bool) (w : Word) (v : ι → A) (i : ι) :
    (query R P b w i).Realize v ↔
    modal (fun x y => RelMap R ![x,y]) w b (v i) (fun x => RelMap P ![x]) := by
  induction w generalizing ι with
  | nil => simp [query]
  | cons c w ih =>
    rw [mcons,query]
    cases mode b c <;> simp [quant,one_iff,ih]

def failSentence (w : Word) : painted.Sentence :=
  one (pcMarkSym.formula₁ (.var (.inr ())) ⊓
    (query pcArcSym pcRedSym true w (.inr ()) ⊓
     (query pcArcSym pcRedSym false w (.inr ())).not))

def Counter (w : Word) (A : Type) [Language.qpTree.Structure A] :=
  ∃ o : A, QTMark o ∧ ¬ Valid QTArc w o
theorem modal_transport [Language.qpTree.Structure A] [Language.qpTree.Structure B] (e : A ≃[Language.qpTree] B)
    (w : Word) (b : Bool) (x : A) (p : B → Prop) :
    modal QTArc w b x (p ∘ e) ↔ modal QTArc w b (e x) p := by
  induction w generalizing x with
  | nil => simp
  | cons c w ih =>
    rw [mcons,mcons]
    have r (z : A) : QTArc x z ↔ QTArc (e x) (e z) := relMap_equiv₂ e qtArc x z
    cases mode b c
    · simp only [quant, Bool.false_eq_true, ite_false]
      rw [e.surjective.exists (p:=fun y => QTArc (e x) y ∧ modal QTArc w b y p)]
      exact exists_congr fun z => and_congr (r z) (ih z)
    · simp only [quant, ite_true]
      rw [e.surjective.forall (p:=fun y => QTArc (e x) y → modal QTArc w b y p)]
      exact forall_congr' fun z => imp_congr (r z) (ih z)

theorem send [Language.qpTree.Structure A] [Language.qpTree.Structure B] (e : A ≃[Language.qpTree] B)
    (w : Word) : Counter w B → Counter w A := by
  simp only [Counter, Valid, Classical.not_not]
  rintro ⟨y,h,p,hp,hn⟩
  obtain ⟨x,rfl⟩ := e.surjective y
  exact ⟨x,(relMap_equiv₁ e qtMark x).mpr h,p ∘ e,
    (modal_transport e w true x p).mpr hp, mt (modal_transport e w false x p).mp hn⟩

def failure (w : Word) : DecisionProblem Language.qpTree where
  Holds := Counter w
  iso_invariant := fun e => ⟨send e.symm w,send e w⟩

def validity (w : Word) := (failure w)ᶜ

theorem paint_correct (w : Word) [Language.qpTree.Structure A] (ρ : paint.Assignment A) :
    (@Language.Sentence.Realize painted A
       (@sumStructure _ _ A _ (paint.structure ρ)) (failSentence w)) ↔
    ∃ o : A, QTMark o ∧ Fails QTArc w o (fun t => ρ .red ![t]) := by
  let := paint.structure ρ
  simp only [failSentence,Language.Sentence.Realize,one_iff,Formula.realize_inf,
    Formula.realize_rel₁, Language.Term.realize_var,Sum.elim_inr,query_iff,Formula.realize_not]
  rfl

theorem inNP (w : Word) : (failure w) ∈ NP := by
  refine ⟨[paint],rfl,failSentence w,?_⟩
  intro A _ _ _
  change Counter w A ↔ ∃ ρ : paint.Assignment A, _
  simp only [Counter,Valid,Classical.not_not]
  constructor
  · rintro ⟨x,h,p,f⟩
    refine ⟨fun i => match i with | .red => fun v : Fin 1 → A => p (v 0),?_⟩
    exact (paint_correct _ _).mpr ⟨x,h,f⟩
  · rintro ⟨ρ,t⟩
    obtain ⟨x,h,f⟩ := (paint_correct w ρ).mp t
    exact ⟨x,h,_,f⟩

end
end Verification
