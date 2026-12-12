import Paper.Classification
namespace Verification
open FirstOrder Language Structure DescriptiveComplexity QP
set_option autoImplicit false
noncomputable section
variable {A I : Type}

/-- Flag false means zero premature stops. True means exactly one.
    A path completed at full depth contributes zero. -/
def Stops (S : I → QP.Rel A) : List I → A → Bool → Prop
  | [], _, b => b=false
  | l::ls, x, false => (∃ y, S l x y) ∧ ∀ y, S l x y → Stops S ls y false
  | l::ls, x, true => (∀ y, ¬S l x y) ∨
      ∃ z, S l x z ∧ Stops S ls z true ∧ ∀ y, S l x y → y ≠ z → Stops S ls y false

def oneStop (A : Type) [Language.qpTree.Structure A] :=
  Explicit 4 A ∧ ∃ o : A, QTMark o ∧ Stops (fun _ : Unit => QTArc) [(),(),(),()] o true

open QP.Tag QP.Stage
theorem sole {B : Type} (F : QP.Rel B) (o : B) (h : ∀ i, ∃ y, F i y) :
    Stops (step F) (steps .first) (root,o) true := by
  have good (x : B) : Stops (step F) [last] (copy,x) false :=
    ⟨⟨(out,x),rfl,rfl⟩,fun _ _ => rfl⟩
  have g (x : B) : Stops (step F) [mid .first,last] (hEdge,x) false := by
    obtain ⟨y,hy⟩ := h x
    refine ⟨⟨(copy,y),rfl,hy⟩,?_⟩
    rintro ⟨t,v⟩ ⟨rfl,_⟩
    exact good v
  have b (x : B) : Stops (step F) [branch,mid .first,last] (edge,x) false := by
    obtain ⟨y,hy⟩ := h x
    refine ⟨⟨(vertex,y),rfl,hy⟩,?_⟩
    rintro ⟨t,v⟩ ⟨rfl,_⟩
    refine ⟨⟨(copy,v),.inl ⟨rfl,rfl⟩⟩,?_⟩
    rintro ⟨t',u⟩ (⟨rfl,_⟩|⟨e,_⟩)
    · exact good u
    · contradiction
  have a : Stops (step F) [mid .first,last] (extra,o) true := by
    refine .inr ⟨(dead,o),⟨by decide,rfl,rfl⟩,.inl ?_,?_⟩
    · rintro ⟨_,_⟩; exact id
    · rintro ⟨_,_⟩ ⟨_,rfl,rfl⟩ ne; exact (ne rfl).elim
  have s : Stops (step F) [branch,mid .first,last] (QP.Tag.star,o) true := by
    refine .inr ⟨(extra,o),.inr ⟨rfl,rfl⟩,a,?_⟩
    rintro ⟨t,v⟩ (rfl|⟨rfl,rfl⟩) ne
    · exact g v
    · exact (ne rfl).elim
  refine .inr ⟨(QP.Tag.star,o),.inl ⟨rfl,rfl⟩,s,?_⟩
  rintro ⟨t,v⟩ (⟨rfl,rfl⟩|rfl) ne
  · exact (ne rfl).elim
  · exact b v

variable [Language.qpTree.Structure A] {m : Nat}
theorem next_inj (p q t : Hist m A) (u : QTArc p q) (v : QTArc p t)
    (e : tip q=tip t) : q=t := by
  obtain ⟨n,_,_,c,a⟩ := (arrow _ _).mp u
  obtain ⟨k,_,_,d,b⟩ := (arrow _ _).mp v
  refine Prod.ext (Fin.ext (by omega)) (funext fun j => ?_)
  by_cases l : j ≤ p.1 ∧ q.1.val<m
  · exact (a j l).symm.trans (b j ⟨l.1, by have := l.2; omega⟩)
  · have u : p.1.val < j.val ∨ m ≤ q.1.val := by
      simp only [Fin.le_def] at l; omega
    exact (c j (by simp only [Fin.le_def]; omega)).trans (e.trans (d j (by simp only [Fin.le_def]; omega)).symm)

variable {B : Type} [Language.setSystem.Structure B] [LinearOrder B] {ls : List Stage}
abbrev PathTable (ls : List Stage) (B : Type) := Hist ls.length ((net ls).Map B)
def state (p : PathTable ls B) := (unpack ls (tip p)).2
def alignedPath (p : PathTable ls B) := tight p ∧ (unpack ls (tip p)).1=p.1

theorem sends (p q : PathTable ls B) (a : alignedPath p) (r : QTArc p q) {l : Stage}
    (h : ls[p.1.val]?=some l) :
    alignedPath q ∧ step normal l (state p) (state q) := by
  obtain ⟨i,j,_,c,_⟩ := (arrow p q).mp r
  obtain ⟨k,t,n,z⟩ := (net_arc ls _ _).mp j
  rw [a.2,h] at n
  cases Option.some.inj n
  rw [a.2] at k
  exact ⟨⟨c,Fin.ext (k.trans i.symm)⟩,z⟩

theorem lifts (p : PathTable ls B) (a : alignedPath p) {l : Stage}
    (h : ls[p.1.val]?=some l) (y : State (Copy B)) (r : step normal l (state p) y) :
    ∃ q, QTArc p q ∧ state q=y := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  let i : Ix ls.length := ⟨p.1.val+1,by omega⟩
  let u := pack ls (i,y)
  have e : QTArc (tip p) u := by
    apply (net_arc _ _ _).mpr
    exact ⟨by rw [a.2]; rfl,l,by rw [a.2,h],r⟩
  obtain ⟨q,t,k⟩ := next_exists p a.1 lt u e
  exact ⟨q,t,by rw [state,k]; rfl⟩

theorem sendsStops (p : PathTable ls B) (a : alignedPath p) (ls' : List Stage)
    (h : ls.drop p.1.val=ls') (b : Bool) (t : Stops (step normal) ls' (state p) b) :
    Stops (fun _ : Unit => QTArc) (ls'.map fun _ => ()) p b := by
  induction ls' generalizing p b with
  | nil => exact t
  | cons l ls' ih =>
    have j : ls[p.1.val]?=some l := by
      have u := congrArg (fun v : List Stage => v[0]?) h
      simpa using u
    have tail (q) (r : QTArc p q) : ls.drop q.1.val=ls' := by
      rw [((arrow _ _).mp r).1,← List.drop_drop,h]; rfl
    have f (q) (r : QTArc p q) := sends p q a r j
    cases b with
    | false =>
      obtain ⟨⟨u,hx⟩,g⟩ := t
      obtain ⟨q,r,_⟩ := lifts p a j u hx
      exact ⟨⟨q,r⟩,fun y m => ih y (f y m).1 (tail y m) _ (g _ (f y m).2)⟩
    | true =>
      rcases t with z | ⟨u,hx,k,g⟩
      · exact .inl fun y r => z _ (f _ r).2
      obtain ⟨q,r,rfl⟩ := lifts p a j u hx
      refine .inr ⟨q,r,ih _ (f q r).1 (tail q r) _ k,?_⟩
      intro y m ne
      refine ih _ (f y m).1 (tail y m) _ (g _ (f y m).2 ?_)
      intro e
      apply ne
      apply next_inj _ _ _ m r
      apply (bij ls).injective
      have u := ((arrow _ _).mp m).1
      have v := ((arrow _ _).mp r).1
      exact Prod.ext (((f y m).1.2).trans ((Fin.ext (u.trans v.symm)).trans (f q r).1.2.symm)) e

theorem firstEncodes : Encodes (base .first) (steps .first) := by
  refine ⟨rfl,fun B F o => ⟨?_,?_⟩⟩
  · rintro ⟨P,g⟩; exact ⟨_,(reduction F o .first P).mp g⟩
  · rintro ⟨p,g⟩; exact ⟨fun z => p z.2,(reduction F o .first _).mpr g⟩

theorem hardness_one_stop : HardOn (base .first) oneStop := by
  apply transfer _ _ firstEncodes
  intro D _ _ _ _
  obtain ⟨a,h⟩ := least D
  let L := steps .first
  let x := pack L (origin L (false,a))
  let p : PathTable L D := constAt 0 x
  have g : QTMark x := (net_mark _ _ a h).mpr rfl
  refine ⟨tree_output (base .first) L D,p,(marked p).mpr ⟨rfl,g,fun _ => rfl⟩,?_⟩
  exact sendsStops p ⟨fun _ _ => rfl,rfl⟩ L rfl true (sole normal (false,a) totalRow)
end
end Verification
