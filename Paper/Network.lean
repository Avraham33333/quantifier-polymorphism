import Paper.Systems
namespace Verification
open FirstOrder Language Structure DescriptiveComplexity QP QP.Tag QP.Stage
set_option autoImplicit false
noncomputable section
variable {A I : Type}
instance : Fintype QP.Tag :=
  ⟨{root,QP.Tag.star,edge,hEdge,extra,vertex,copy,delay,dead,out},by intro a; cases a <;> simp⟩
instance : Nonempty QP.Tag := ⟨root⟩

abbrev K (ls : List Stage) := Fin (ls.length+1) × QP.Tag × Bool
def same (x y : I) (s t : Bool) : LS.Formula I :=
  truth (t=s) ⊓ (Language.Term.var y).equal (.var x)

def move (x y : I) (s t : Bool) (l : Stage) (i j : QP.Tag) : LS.Formula I :=
  let eq := same x y s t
  let f := normF x y t
  match l,i with
  | idle,_ => truth (j=i) ⊓ eq
  | start,_ => (truth (j=QP.Tag.star) ⊓ eq) ⊔ truth (j=edge)
  | branch,QP.Tag.star => truth (j=hEdge) ⊔ (truth (j=extra) ⊓ eq)
  | branch,edge => truth (j=vertex) ⊓ f
  | mid .second,hEdge => truth (j=delay) ⊓ eq
  | mid _,hEdge => truth (j=copy) ⊓ f
  | mid k,extra => truth (k≠.second ∧ j=dead) ⊓ eq
  | mid k,vertex => (truth (j=copy) ⊓ eq) ⊔ (truth (k=.third ∧ j=dead) ⊓ eq)
  | last,copy => truth (j=out) ⊓ eq
  | last,delay => truth (j=out) ⊓ f
  | _,_ => ⊥

variable [Language.setSystem.Structure A] [LinearOrder A]
theorem move_ok (x y : I) (s t : Bool) (l : Stage) (i j : QP.Tag) (v : I → A) :
    (move x y s t l i j).Realize v ↔ step normal l (i,s,v x) (j,t,v y) := by
  have eq : (same x y s t).Realize v ↔ (t,v y)=(s,v x) := by
    simp [same,Prod.mk.injEq]
  cases l with
  | mid k => cases k <;> cases i <;> simp [move,step,eq,norm_ok x y s t]
  | _ => cases i <;> simp [move,step,eq,norm_ok x y s t]

def link (ls : List Stage) (p q : K ls) : LS.Formula (Fin 2 × Fin 1) :=
  truth (q.1.val = p.1.val+1) ⊓
    match ls[p.1.val]? with
    | some l => move (0,0) (1,0) p.2.2 q.2.2 l p.2.1 q.2.1
    | none => ⊥

def net (ls : List Stage) : FOInterpretation LS Language.qpTree (K ls) 1 where
  relFormula {n} R := match n,R with
    | _,.mark => fun t =>
      truth ((t 0).1.val=0 ∧ (t 0).2.1=root ∧ (t 0).2.2=false) ⊓ minF (0,0)
    | _,.arc => fun t => link ls (t 0) (t 1)

def unpack (ls : List Stage) (z : (net ls).Map A) : World ls (Copy A) :=
  (z.1.1,z.1.2.1,z.1.2.2,z.2 0)
def pack (ls : List Stage) (z : World ls (Copy A)) : (net ls).Map A :=
  ((z.1,z.2.1,z.2.2.1), fun _ => z.2.2.2)
def bij (ls : List Stage) : (net ls).Map A ≃ World ls (Copy A) :=
  ⟨unpack ls,pack ls,fun _ => Prod.ext rfl (funext fun i => congrArg _ (Subsingleton.elim 0 i)),
    fun _ => rfl⟩

theorem net_arc (ls : List Stage) (z z' : (net ls).Map A) :
    QTArc z z' ↔ frame ls normal (unpack ls z) (unpack ls z') := by
  rw [QTArc,FOInterpretation.relMap_map]
  change (link ls z.1 z'.1).Realize (fun p => (![z,z'] p.1).2 p.2) ↔ _
  unfold link frame unpack
  simp only [Formula.realize_inf,truthOk]
  apply and_congr_right
  intro _
  cases e : ls[z.1.1.val]? with
  | none => simp
  | some l =>
    rw [move_ok]
    simp

theorem net_mark (ls : List Stage) (z : (net ls).Map A) (a : A) (ha : ∀ y, a ≤ y) :
    QTMark z ↔ unpack ls z = origin ls (false,a) := by
  rw [QTMark,FOInterpretation.relMap_map]
  change (truth (z.1.1.val=0 ∧ z.1.2.1=root ∧ z.1.2.2=false) ⊓
    minF (L:=Language.setSystem) ((0,0) : Fin 1 × Fin 1)).Realize
    (fun p => (![z] p.1).2 p.2) ↔ _
  rw [Formula.realize_inf,truthOk,realize_minF]
  have e : (∀ u, z.2 0 ≤ u) ↔ z.2 0 = a :=
    ⟨fun h => le_antisymm (h a) (ha _), fun h => h.symm ▸ ha⟩
  change (_ ∧ ∀ u, z.2 0 ≤ u) ↔ _
  rw [e]
  simp only [unpack,origin,Prod.mk.injEq,Fin.ext_iff,and_assoc]

theorem across {B C : Type} (e : B ≃ C) (R : QP.Rel B) (S : QP.Rel C)
    (g : ∀ x y, R x y ↔ S (e x) (e y)) (w : Word) (x : B) :
    (¬Valid R w x) ↔ ¬Valid S w (e x) := by
  have p (b : Bool) (P : C → Prop) (u : B) :
      modal R w b u (P ∘ e) ↔ modal S w b (e u) P := by
    induction w generalizing u with
    | nil => simp
    | cons c w ih =>
      rw [mcons,mcons]
      cases mode b c
      · simp only [quant,Bool.false_eq_true,ite_false]
        rw [e.surjective.exists (p:=fun v => S (e u) v ∧ modal S w b v P)]
        exact exists_congr fun v => and_congr (g u v) (ih v)
      · simp only [quant,ite_true]
        rw [e.surjective.forall (p:=fun v => S (e u) v → modal S w b v P)]
        exact forall_congr' fun v => imp_congr (g u v) (ih v)
  simp only [Valid,Classical.not_not]
  constructor
  · rintro ⟨P,a,b⟩
    have e' : (P ∘ e.symm) ∘ e = P := by funext y; simp
    refine ⟨P ∘ e.symm,(p _ _ _).mp ?_,mt (p _ _ _).mpr ?_⟩ <;> rwa [e']
  · rintro ⟨P,a,b⟩
    exact ⟨_,(p _ _ _).mpr a,mt (p _ _ _).mp b⟩

theorem least (A : Type) [LinearOrder A] [Finite A] [Nonempty A] : ∃ x : A, ∀ y, x ≤ y := by
  let := Fintype.ofFinite A
  exact ⟨Finset.univ.min' Finset.univ_nonempty,fun y => Finset.univ.min'_le y (Finset.mem_univ _)⟩

def Encodes (w : Word) (ls : List Stage) :=
  ls.length=w.length ∧ ∀ (B : Type) (F : QP.Rel B) (o : B),
    (∃ p, Fits (step F) ls w (root,o) p) ↔ ∃ p, Split F p

def firstReduction (w : Word) (ls : List Stage) (r : Encodes w ls) :
    SetSplitting ≤ᶠᵒ[≤] failure w where
  Tag := K ls
  dim := 1
  toInterpretation := net ls
  correct A _ _ _ _ := by
    obtain ⟨a,ha⟩ := least A
    let u := origin ls (false,a)
    have f (x : (net ls).Map A) (h : QTMark x) :
        ¬Valid QTArc w x ↔ SetSplitting A := by
      rw [across (bij ls) _ _ (net_arc ls)]
      change (¬Valid (frame ls normal) w (unpack ls x)) ↔ _
      rw [(net_mark ls x a ha).mp h,frame_gap _ _ _ _ r.1,r.2,splitEquiv]
    constructor
    · intro h
      have h0 : QTMark (pack ls u) := (net_mark _ _ a ha).mpr rfl
      exact ⟨_,h0,(f _ h0).mpr h⟩
    · rintro ⟨x,h,t⟩
      exact (f _ h).mp t
end
end Verification
