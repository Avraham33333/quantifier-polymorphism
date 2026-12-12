import Paper.Network
namespace Verification
open FirstOrder Language Structure DescriptiveComplexity QP
set_option autoImplicit false
noncomputable section
variable {A I : Type}

/- An adjacency table for the rooted component. Unused records are ignored.
   Final labels have one record per value. At every earlier level a child
   has at most one parent. Its record id is also its (distinct) edge label. -/
def Explicit (m : Nat) (A : Type) [Language.qpTree.Structure A] :=
  ∃ (o : A) (d : A → Fin (m+1)), (∀ x, QTMark x ↔ x=o) ∧ (d o).val=0 ∧
    (∀ x y, QTArc x y → (d y).val=(d x).val+1) ∧
    ∀ x y t, QTArc x t → QTArc y t → (d t).val<m → x=y

variable {m : Nat}
abbrev Ix (m : Nat) := Fin (m+1)
def conj (l : List I) {J : Type} (f : I → Language.qpTree.Formula J) :=
  l.foldr (fun i φ => f i ⊓ φ) ⊤
variable [Language.qpTree.Structure A]
theorem conj_iff {J : Type} (l : List I) (f : I → Language.qpTree.Formula J) (v : J → A) :
    (conj l f).Realize v ↔ ∀ i ∈ l, (f i).Realize v := by
  induction l <;> simp_all [conj]
def agree (r : Ix m → Prop) (u v : Ix m → I) : Language.qpTree.Formula I :=
  conj (List.finRange (m+1)) fun i =>
    (truth (r i)).imp ((Language.Term.var (u i)).equal (.var (v i)))
@[simp] theorem agree_iff (r : Ix m → Prop) (u v : Ix m → I) (a : I → A) :
    (agree r u v).Realize a ↔ ∀ i, r i → a (u i)=a (v i) := by
  simp [agree,conj_iff]
def inflate (m : Nat) : FOInterpretation Language.qpTree Language.qpTree (Ix m) (m+1) where
  relFormula {n} R := match n,R with
    | _, .mark => fun t =>
      truth ((t 0).val=0) ⊓ (qtMark.formula₁ (.var (0,t 0)) ⊓
        agree (fun _ : Ix m => True) (Prod.mk 0) (fun _ => (0,t 0)))
    | _, .arc => fun t =>
      truth ((t 1).val=(t 0).val+1) ⊓
      (qtArc.formula₂ (.var (0,t 0)) (.var (1,t 1)) ⊓
      (agree (fun i => t 0 ≤ i) (Prod.mk 0) (fun _ => (0,t 0)) ⊓
      (agree (fun i => t 1 ≤ i ∨ (t 1).val=m) (Prod.mk 1) (fun _ => (1,t 1)) ⊓
       agree (fun i => i ≤ t 0 ∧ (t 1).val<m) (Prod.mk 0) (Prod.mk 1))))

abbrev Hist (m : Nat) (A : Type) := (inflate m).Map A
def tip (p : Hist m A) := p.2 p.1
def constAt (i : Ix m) (a : A) : Hist m A := (i,fun _ => a)
def tight (p : Hist m A) := ∀ j, p.1 ≤ j ∨ p.1.val=m → p.2 j=tip p
theorem marked (p : Hist m A) :
    QTMark p ↔ p.1.val=0 ∧ QTMark (tip p) ∧ ∀ j, p.2 j=tip p := by
  rw [QTMark,FOInterpretation.relMap_map]
  simp only [inflate,Formula.realize_inf,Formula.realize_rel₁,
    Language.Term.realize_var,truthOk,agree_iff,forall_const]
  rfl
theorem arrow (p q : Hist m A) :
    QTArc p q ↔ q.1.val=p.1.val+1 ∧ QTArc (tip p) (tip q) ∧
    (∀ j, p.1 ≤ j → p.2 j=tip p) ∧ tight q ∧
    ∀ j, j ≤ p.1 ∧ q.1.val<m → p.2 j=q.2 j := by
  rw [QTArc,FOInterpretation.relMap_map]
  simp only [inflate,Formula.realize_inf,Formula.realize_rel₂,
    Language.Term.realize_var,truthOk,agree_iff]
  rfl
theorem explicit (o : A) (h : ∀ x, QTMark x ↔ x=o) (m : Nat) : Explicit m (Hist m A) := by
  refine ⟨constAt 0 o,Prod.fst,?_,rfl,fun x y g => ((arrow x y).mp g).1,?_⟩
  · intro x
    rw [marked,h]
    constructor
    · rintro ⟨l,e,f⟩
      exact Prod.ext (Fin.ext l) (funext fun j => (f j).trans e)
    · rintro rfl; exact ⟨rfl,rfl,fun _ => rfl⟩
  · intro x y t hx hy l
    obtain ⟨lx,_,cx,_,ax⟩ := (arrow x t).mp hx
    obtain ⟨ly,_,cy,_,ay⟩ := (arrow y t).mp hy
    have e : x.1=y.1 := Fin.ext (by omega)
    have a (j) (b : j ≤ x.1) : x.2 j=y.2 j :=
      (ax j ⟨b,l⟩).trans (ay j ⟨e ▸ b,l⟩).symm
    have u : tip x=tip y := (a _ le_rfl).trans (congrArg y.2 e)
    refine Prod.ext e (funext fun j => ?_)
    rcases le_total j x.1 with b|b
    · exact a _ b
    · exact (cx j b).trans (u.trans (cy j (e ▸ b)).symm)

theorem next_exists (p : Hist m A) (c : tight p) (l : p.1.val<m)
    (y : A) (h : QTArc (tip p) y) : ∃ q, QTArc p q ∧ tip q=y := by
  let k : Ix m := ⟨p.1.val+1,by omega⟩
  let q : Hist m A := (k,fun j => if j ≤ p.1 ∧ k.val<m then p.2 j else y)
  have u : tip q=y := ite_eq_right (by simp only [Fin.le_def,q,k]; omega)
  refine ⟨q,(arrow _ _).mpr ⟨rfl,by rwa [u],fun j t => c j (.inl t),?_,?_⟩,u⟩
  · intro j b
    rw [u]
    apply ite_eq_right
    change k ≤ j ∨ k.val=m at b
    simp only [Fin.le_def,k] at *
    omega
  · exact fun j t => (ite_eq_left t).symm

def leaf (m : Nat) (a : A) := constAt (m:=m) ⟨m,by omega⟩ a

theorem unfolded (w : Word) (b : Bool) (p : Hist m A) (c : tight p)
    (h : p.1.val+w.length=m) (P : Hist m A → Prop) :
    modal QTArc w b p P ↔ modal QTArc w b (tip p) (P ∘ leaf m) := by
  induction w generalizing p with
  | nil =>
    simp at h
    have e : p=leaf m (tip p) := Prod.ext (Fin.ext h) (funext fun j => c j (.inr h))
    simp only [mnil,Function.comp_apply]
    exact iff_of_eq (congrArg P e)
  | cons a w ih =>
    simp only [List.length_cons] at h
    have f (q) (r : QTArc p q) := (arrow p q).mp r
    have u (q) (r : QTArc p q) :=
      ih q (f q r).2.2.2.1 (by have := (f q r).1; omega)
    have g := next_exists p c (by omega)
    rw [mcons,mcons]
    cases mode b a
    · simp only [quant,Bool.false_eq_true,ite_false]
      constructor
      · rintro ⟨q,r,z⟩; exact ⟨_,(f q r).2.1,(u q r).mp z⟩
      · rintro ⟨y,r,z⟩
        obtain ⟨q,t,rfl⟩ := g y r
        exact ⟨_,t,(u q t).mpr z⟩
    · simp only [quant,ite_true]
      constructor
      · intro z y r
        obtain ⟨q,t,rfl⟩ := g y r
        exact (u q t).mp (z q t)
      · intro z q t
        exact (u q t).mpr (z _ (f q t).2.1)

theorem inflate_iff (w : Word) (A : Type) [Language.qpTree.Structure A] :
    Counter w A ↔ Counter w (Hist w.length A) := by
  simp only [Counter,Valid,Classical.not_not]
  constructor
  · rintro ⟨x,r,P,h,g⟩
    let p := constAt (m:=w.length) 0 x
    have k (b : Bool) := unfolded w b p (fun _ _ => rfl) (by simp [p,constAt]) (P ∘ tip)
    exact ⟨_,(marked p).mpr ⟨rfl,r,fun _ => rfl⟩,_,(k _).mpr h,mt (k _).mp g⟩
  · rintro ⟨p,r,P,h,g⟩
    obtain ⟨l,b,e⟩ := (marked p).mp r
    have k (u : Bool) := unfolded w u p (fun j _ => e j) (by simp [l]) P
    exact ⟨_,b,_,(k _).mp h,mt (k _).mpr g⟩

end
end Verification
