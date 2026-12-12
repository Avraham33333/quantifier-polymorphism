import QuantifierPolymorphism.Chains
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false
variable {A : Type}

def modal (R : Rel A) (w : Word) (b : Bool) (x : A) (P : A → Prop) :=
  play (fun _ : Unit => R) (List.replicate w.length ()) w b x P
def Fails (R : Rel A) (w : Word) (x : A) (P : A → Prop) :=
  modal R w true x P ∧ ¬modal R w false x P
def Valid (R : Rel A) (w : Word) (x : A) := ¬∃ P, Fails R w x P

@[simp] theorem mnil (R : Rel A) (b : Bool) (x : A) (P : A → Prop) :
    modal R [] b x P ↔ P x := Iff.rfl
theorem mcons (R : Rel A) (c : Role) (w : Word) (b : Bool) (x : A) (P : A → Prop) :
    modal R (c::w) b x P ↔ quant (mode b c) (R x) (fun y => modal R w b y P) := by
  simp only [modal,List.length_cons,List.replicate_succ,play]
theorem mm {R : Rel A} {w : Word} {b : Bool} {x : A} {P Q : A → Prop}
    (h : ∀ z, P z → Q z) : modal R w b x P → modal R w b x Q := by
  unfold modal
  rw [← chain_run _ _ _ _ _ _ (List.length_replicate ..),
      ← chain_run _ _ _ _ _ _ (List.length_replicate ..)]
  exact nested_mono (fun p _ _ => h _)

def reach (R : Rel A) : Nat → Rel A
  | 0, x, z => x=z
  | n+1, x, z => ∃ y, reach R n x y ∧ R y z
theorem reach_cons (R : Rel A) (n : Nat) (x z : A) :
    reach R (n+1) x z ↔ ∃ y, R x y ∧ reach R n y z := by
  induction n generalizing z with
  | zero => simp [reach]
  | succ n ih =>
    rw [reach]
    simp only [ih]
    constructor
    · rintro ⟨u,⟨v,h,k⟩,l⟩; exact ⟨v,h,_,k,l⟩
    · rintro ⟨v,h,u,k,l⟩; exact ⟨u,⟨v,h,k⟩,l⟩

-- A side b is tested for truth on the left and falsity on the right.
def sign (b : Bool) (p : Prop) := if b then p else ¬p
def block (b : Bool) (w : Word) := if b then ¬LAlt w else ¬RAlt w
def pureBlock (b : Bool) (w : Word) := ∀ c ∈ w, mode b c = b
def lengthBlock (b : Bool) : Word → Nat
  | [] => 0
  | c::w => if mode b c = b then w.length + 1 else lengthBlock b w

theorem sign_cons (R : Rel A) (c : Role) (w : Word) (b : Bool) (x : A) (P : A → Prop) :
    sign b (modal R (c::w) b x P) ↔
    quant (mode b c == b) (R x) (fun y => sign b (modal R w b y P)) := by
  cases c <;> cases b <;> simp [sign,mcons,quant,mode,Classical.not_forall]

theorem pure_eval (R : Rel A) (w : Word) (b : Bool) (x : A) (P : A → Prop)
    (h : pureBlock b w) :
    sign b (modal R w b x P) ↔ ∀ z, reach R w.length x z → sign b (P z) := by
  induction w generalizing x with
  | nil => simp [reach]
  | cons c w ih =>
    simp [pureBlock] at h
    rw [sign_cons,h.1]
    simp only [quant,beq_self_eq_true,ite_true,List.length_cons,reach_cons,ih _ h.2]
    constructor
    · rintro k z ⟨y,r,t⟩; exact k y r z t
    · exact fun k y r z t => k z ⟨y,r,t⟩

theorem canonical (R : Rel A) (w : Word) (b : Bool) (x : A) (P : A → Prop)
    (h : block b w) (g : sign b (modal R w b x P)) :
    ∃ y, sign b (modal R w b x (fun z => sign b (reach R (lengthBlock b w) y z))) ∧
      ∀ z, reach R (lengthBlock b w) y z → sign b (P z) := by
  induction w generalizing x with
  | nil =>
    refine ⟨x,?_,?_⟩ <;> cases b <;> simp_all [reach,sign,lengthBlock]
  | cons c w ih =>
    by_cases e : mode b c=b
    · have p : pureBlock b (c::w) := by
        intro d hd
        cases b <;> cases c <;> cases d <;>
          simp [block,mode,LAlt,RAlt,sub2] at * <;> grind
      rw [lengthBlock,ite_eq_left e]
      refine ⟨x,(pure_eval _ _ _ _ _ p).mpr ?_,(pure_eval _ _ _ _ _ p).mp g⟩
      intro z hz; cases b <;> simp_all [sign]
    · have h' : block b w := by
        cases b <;> simp [block,LAlt,RAlt,sub2] at * <;> grind
      rw [sign_cons] at g
      simp only [quant,beq_iff_eq,e,ite_false] at g
      obtain ⟨y,r,gy⟩ := g
      obtain ⟨v,k,l⟩ := ih y h' gy
      rw [lengthBlock,ite_eq_right e]
      refine ⟨v,?_,l⟩
      rw [sign_cons]; simp only [quant,beq_iff_eq,e,ite_false]
      exact ⟨y,r,k⟩

theorem easy_alt (R : Rel A) (w : Word) (b : Bool) (x : A) (h : block b w) :
    (∃ P, Fails R w x P) ↔
    ∃ y, Fails R w x (fun z => sign b (reach R (lengthBlock b w) y z)) := by
  refine ⟨?_,fun ⟨_,hy⟩ => ⟨_,hy⟩⟩
  rintro ⟨P,l,r⟩
  cases b
  · obtain ⟨y,g,i⟩ := canonical R w false x P h r
    exact ⟨y,mm (fun z p hz => i z hz p) l,g⟩
  · obtain ⟨y,g,i⟩ := canonical R w true x P h l
    exact ⟨y,g,fun h' => r (mm i h')⟩

theorem easy_constant (R : Rel A) (w : Word) (x : A) (h : ¬Triple w) :
    (∃ P, Fails R w x P) ↔ Fails R w x (fun _ => True) ∨ Fails R w x (fun _ => False) := by
  have e (P) := fits_gap (fun _ : Unit => R) (List.replicate w.length ()) w x P
    (List.length_replicate ..)
  constructor
  · rintro ⟨P,g⟩; exact (constants h ((e P).mp g)).imp ((e _).mpr) ((e _).mpr)
  · rintro (g|g) <;> exact ⟨_,g⟩
end QP
