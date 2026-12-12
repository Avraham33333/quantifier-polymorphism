import QuantifierPolymorphism.Modal
namespace QP
open Role Term
set_option autoImplicit false
set_option grind.warning false
variable {A : Type}
abbrev Sentence := FO Unit
def models (R : Rel A) (o : A) (f : Sentence) (a : Nat → A) :=
  f.eval (fun _ => True) (fun _ => R) o a

def Term.lift : Term → Term | point => point | var i => var (i+1)
@[simp] theorem lift_val (o : A) (a : Nat → A) (x : A) (t : Term) :
    t.lift.val o (push a x) = t.val o a := by cases t <;> rfl

def path : Nat → Term → Term → Sentence
  | 0, s, t => .eq s t
  | n+1, s, t => .ex (.and (path n s.lift (.var 0)) (.rel () (.var 0) t.lift))
def polarity (b : Bool) (f : Sentence) := if b then f else .neg f
inductive EndTest where
  | bit (k : Bool)
  | cone (b : Bool) (n : Nat)
def atom : EndTest → Term → Term → Sentence
  | .bit k, _, _ => polarity k (.eq point point)
  | .cone b n, s, t => polarity b (path n s t)
def EndTest.holds (R : Rel A) : EndTest → A → A → Prop
  | .bit k, _ => fun _ => k=true
  | .cone b n, x => fun y => sign b (reach R n x y)
def translate (p : EndTest) (b : Bool) : Word → Term → Term → Sentence
  | [], s, t => atom p s t
  | c::w, s, t => polarity (!mode b c) (.ex (.and (.rel () t.lift (.var 0))
      (polarity (!mode b c) (translate p b w s.lift (.var 0)))))
def gapFO (w : Word) (p : EndTest) : Sentence :=
  .and (translate p true w (.var 0) point) (.neg (translate p false w (.var 0) point))

theorem path_ok (R : Rel A) (o : A) (a : Nat → A) (n : Nat) (s t : Term) :
    models R o (path n s t) a ↔ reach R n (s.val o a) (t.val o a) := by
  unfold models
  induction n generalizing s t a with
  | zero => rfl
  | succ n ih => simp only [path,FO.eval,true_and,ih,lift_val,reach]; rfl
theorem atom_ok (R : Rel A) (o : A) (a : Nat → A) (p : EndTest) (s t : Term) :
    models R o (atom p s t) a ↔ EndTest.holds R p (s.val o a) (t.val o a) := by
  cases p with
  | bit k => cases k <;> simp [atom,models,polarity,FO.eval,EndTest.holds]
  | cone b n =>
    have ih := path_ok R o a n s t
    unfold models at *
    cases b <;> simp [EndTest.holds,atom,sign,polarity,FO.eval,ih]

theorem translate_ok (R : Rel A) (o : A) (a : Nat → A) (p : EndTest) (b : Bool)
    (w : Word) (s t : Term) :
    models R o (translate p b w s t) a ↔
      modal R w b (t.val o a) (EndTest.holds R p (s.val o a)) := by
  unfold models
  induction w generalizing s t a with
  | nil => exact atom_ok R o a p s t
  | cons c w ih =>
    rw [mcons,translate]
    cases mode b c <;> simp [polarity,quant,FO.eval,ih,lift_val]
    <;> rfl

theorem gapFO_ok (R : Rel A) (o : A) (a : Nat → A) (w : Word) (p : EndTest) :
    models R o (gapFO w p) a ↔ Fails R w o (EndTest.holds R p (a 0)) := by
  exact and_congr (translate_ok R o a p true w _ _) (not_congr (translate_ok R o a p false w _ _))

def Enumerated (A : Type) := ∃ l : List A, ∀ x, x ∈ l
def Definable (w : Word) :=
  ∃ f : Sentence, ∀ (A : Type), Enumerated A → ∀ (R : Rel A) (o : A),
    models R o f (fun _ => o) ↔ Valid R w o

theorem positive (w : Word) (h : ¬Hard w) :
    ∃ f : Sentence, ∀ (A : Type) (R : Rel A) (o : A) (a : Nat → A),
      models R o f a ↔ Valid R w o := by
  by_cases h0 : Triple w
  · have hb : ∃ b, block b w := by
      by_cases hl : LAlt w
      · exact ⟨false,fun hr => h ⟨h0,hl,hr⟩⟩
      · exact ⟨true,hl⟩
    obtain ⟨b,hb⟩ := hb
    refine ⟨.neg (.ex (gapFO w (.cone b (lengthBlock b w)))),fun A R o a => ?_⟩
    rw [Valid,easy_alt _ _ b _ hb]
    change (¬∃ y, True ∧ models R o _ (push a y)) ↔ _
    simp only [true_and,gapFO_ok,EndTest.holds,push]
  · refine ⟨.and (.neg (gapFO w (.bit true))) (.neg (gapFO w (.bit false))),
      fun A R o a => ?_⟩
    rw [Valid,easy_constant _ _ _ h0,not_or]
    change (¬models R o (gapFO w (.bit true)) a) ∧ (¬models R o (gapFO w (.bit false)) a) ↔ _
    simp [gapFO_ok,EndTest.holds]

theorem easy_def (w : Word) (h : ¬Hard w) : Definable w := by
  obtain ⟨f,g⟩ := positive w h
  exact ⟨f,fun A _ R x => g A R x _⟩
end QP
