import Paper.Logic

/- Translate the restricted syntax into Mathlib's first-order formulas.
   At declaration n (counting from zero), exactly n earlier variables
   and the current variable are available. -/
namespace GuardLanguage
open FirstOrder Language Structure QP
set_option autoImplicit false
noncomputable section
variable {L : Language.{0,0}} {A I : Type} [L.Structure A]
abbrev Guards (L : Language.{0,0}) := (n : Nat) → L.Formula (Fin (n+1))

def call (g : Guards L) (p : List I) (x : I) : L.Formula I :=
  (g p.length).relabel fun i => p.getD i.val x

def applied (g : Guards L) (n : Nat) (p : List A) (x : A) :=
  (g n).Realize fun i => p.getD i.val x

def scope (g : Guards L) (p : List A) : QP.Scope A := fun u x =>
  applied g (p++u).length (p++u) x

theorem bindScope (g : Guards L) (p : List A) (x : A) :
    QP.down (scope g p) x=scope g (p++[x]) := by
  funext u y
  simp [QP.down,scope,List.append_assoc]

theorem call_ok (g : Guards L) (p : List I) (x : I) (v : I → A) :
    (call g p x).Realize v ↔ scope g (p.map v) [] (v x) := by
  simp only [scope,List.append_nil,List.length_map]
  simp [call,applied,Formula.realize_relabel,Function.comp_def]

def closedCode (g : Guards L) : QP.Test → {J : Type} → List J → L.Formula J
  | .lit b,_,_ => if b then ⊤ else ⊥
  | .neg f,_,p => (closedCode g f p).not
  | .both f h,_,p => closedCode g f p ⊓ closedCode g h p
  | .either f h,_,p => closedCode g f p ⊔ closedCode g h p
  | .bind b f,_,p =>
    let past := p.map (@Sum.inl _ Unit)
    let guard := call g past (.inr ())
    let z := closedCode g f (past++[.inr ()])
    if b then (Verification.one (guard ⊓ z.not)).not else Verification.one (guard ⊓ z)

theorem closed_ok (g : Guards L) (u : QP.Test) (p : List I) (v : I → A) :
    (closedCode g u p).Realize v ↔ u.holds (scope g (p.map v)) := by
  induction u generalizing I with
  | lit b => cases b <;> simp [closedCode,QP.Test.holds]
  | neg f ih => simp [closedCode,QP.Test.holds,ih]
  | both f h a b | either f h a b => simp [closedCode,QP.Test.holds,a,b]
  | bind b f ih =>
    cases b <;> simp [closedCode,Formula.realize_not,Verification.one_iff,call_ok,ih,
      List.map_map,Sum.elim_comp_inl,QP.Test.holds,QP.quant,bindScope]

def openCode (g : Guards L) : QP.Open → List I → List I → L.Formula I
  | .test f,p,_ => closedCode g f p
  | .both f h,p,s => openCode g f p s ⊓ openCode g h p s
  | .imp f h,p,s => (openCode g f p s).imp (openCode g h p s)
  | .next _,_,[] => ⊥
  | .next f,p,x::s => openCode g f (p++[x]) s

theorem open_ok (g : Guards L) (u : QP.Open) (p s : List I) (v : I → A) :
    (openCode g u p s).Realize v ↔ u.holds (scope g (p.map v)) (s.map v) := by
  induction u generalizing p s with
  | test => exact closed_ok _ _ _ _
  | both f h a b | imp f h a b => simp [openCode,QP.Open.holds,a,b]
  | next f ih => cases s <;> simp [openCode,QP.Open.holds,ih,bindScope]

def decision (g : Guards L) (w : Word) (r : Nat) : L.Sentence :=
  closedCode g (D w r) []
def witness (g : Guards L) (w : Word) (r : Nat) : L.Formula (Fin r) :=
  openCode g (W w r) [] (List.finRange r)

theorem witness_ok (g : Guards L) (w : Word) (r : Nat) (v : Fin r → A) :
    (witness g w r).Realize v ↔ (W w r).holds (scope g []) (List.ofFn v) := by
  rw [witness,open_ok]
  simp [List.finRange,List.map_ofFn,Function.comp_def]

def target {r : Nat} (φ : L.Formula (Fin r)) : Target A := fun p =>
  ∃ v : Fin r → A, List.ofFn v=p.take r ∧ φ.Realize v

theorem atPrefix (g : Guards L) (w : Word) (r : Nat) (p : List A) (h : r ≤ p.length) :
    target (witness g w r) p ↔ (W w r).holds (scope g []) p := by
  have l : (p.take r).length=r := by simp [h]
  have make (s : List A) (n : s.length=r) : ∃ v : Fin r → A, List.ofFn v=s := by
    subst r
    exact ⟨s.get,List.ofFn_get s⟩
  rw [← (W w r).take (scope g []) p r (width_bound w r)]
  constructor
  · rintro ⟨v,e,k⟩
    rw [← e]
    exact (witness_ok _ _ _ _).mp k
  · intro k
    obtain ⟨v,e⟩ := make _ l
    exact ⟨v,e,(witness_ok _ _ _ _).mpr (by rwa [e])⟩

/-- The two ordinary formulas are chosen before the structure. -/
theorem uniformFO (g : Guards L) (w : Word) (r : Nat) (hr : r ≤ w.length) :
    ∃ (d : L.Sentence) (f : L.Formula (Fin r)),
    ∀ (B : Type) [L.Structure B],
      let G := scope (A:=B) g []
      (Can G w r ↔ Language.Sentence.Realize B d) ∧
      (Language.Sentence.Realize B d ↔ Gap G w (target f)) := by
  refine ⟨decision g w r,witness g w r,fun B _ => ?_⟩
  let G := scope (A:=B) g []
  have d : Language.Sentence.Realize B (decision g w r) ↔ (D w r).holds G :=
    closed_ok g (D w r) [] (default : Empty → B)
  have e (b : Bool) : run G w b (target (witness g w r)) ↔ run G w b ((W w r).holds G) :=
    run_congr fun p m _ => atPrefix _ _ _ p (by omega)
  obtain ⟨a,c⟩ := fixed_pair G w r
  exact ⟨a.trans d.symm,d.trans (c.trans (and_congr (e true).symm (not_congr (e false).symm)))⟩
end
end GuardLanguage
