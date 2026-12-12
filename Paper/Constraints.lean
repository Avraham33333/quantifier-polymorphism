import Paper.Direct
/- A small, proof-producing interface to CNF. Every construction returns
the actual clauses and the certified bit program that prints them. -/
namespace ClassicalTM
open BitModel Fast
set_option autoImplicit false
abbrev Coloring := Bits → Bool
def Spec {X : Type} [SizeOf X] [Physical.Wire X] (R : X → Coloring → Prop) :=
  ∃ f : X → CNF, Fast f ∧ ∀ x v, models v (f x) ↔ R x v
namespace Spec
variable {X Y : Type} [SizeOf X] [Physical.Wire X] [SizeOf Y] [Physical.Wire Y]
  {A : Type} {R S : X → Coloring → Prop}

theorem equiv (h : Spec R) (e : ∀ x v, R x v ↔ S x v) : Spec S := by
  obtain ⟨f,b,g⟩ := h;exact ⟨f,b,fun x v => (g x v).trans (e x v)⟩
theorem pull {f : Y → X} (h : Spec R) (k : Fast f) : Spec (fun x v => R (f x) v) := by
  obtain ⟨g,b,e⟩ := h;exact ⟨_,b.comp k,fun x v => e (f x) v⟩
theorem andS (h : Spec R) (k : Spec S) : Spec (fun x v => R x v ∧ S x v) := by
  obtain ⟨f,a,b⟩ := h;obtain ⟨g,c,d⟩ := k
  exact ⟨_,a.cat c,fun x v => (models_append _ _ _).trans (and_congr (b x v) (d x v))⟩
theorem fixed (P : Prop) : Spec (fun _ : X => fun _ => P) := by
  classical
  by_cases h : P
  · exact ⟨_,const [],fun x v => by simp [models,h]⟩
  · exact ⟨_,const [[]],fun x v => by simp [h]⟩
theorem lit {a : X → Bits} (h : Fast a) : Spec (fun x v => v (a x)=true) :=
  ⟨_,(h.pair (const true)).one.one,fun x v => by simp⟩
theorem assumeBit {a : X → Bits} (h : Fast a) (b : Bool) (k : Spec R) :
    Spec (fun x v => v (a x)=b → R x v) := by
  obtain ⟨g,c,d⟩ := k
  have z : Fast (fun x => (g x).map (fun l => (a x,!b)::l)) :=
    c.map (((h.comp input.fst).pair (const _)).push input.snd)
  refine ⟨_,z,fun x v => ?_⟩
  dsimp only; rw [← d]
  simp only [models,List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,sat_cons]
  cases b <;> cases t : v (a x) <;> simp

theorem given {a : X → Bits} (h : Fast a) (k : Spec R) :
    Spec (fun x v => v (a x)=true → R x v) := assumeBit h true k
theorem whenB {b : X → Bool} (hb : Fast b) (h : Spec R) :
    Spec (fun x v => b x=true → R x v) := by
  obtain ⟨f,k,j⟩ := h
  refine ⟨_,hb.branch k (const []),fun x v => ?_⟩
  dsimp only; rw [←j];cases e : b x <;> simp [models]
theorem choose {b : X → Bool} (hb : Fast b) (h : Spec R) (k : Spec S) :
    Spec (fun x v => if b x then R x v else S x v) :=
  ((whenB hb h).andS (whenB hb.flip k)).equiv (by intro x v;cases b x <;>simp)

theorem allList (l : List A) (R : A → X → Coloring → Prop) (p : ∀ i, Spec (R i)) :
    Spec (fun x v => ∀ i∈l, R i x v) := by
  induction l with
  | nil => simpa using (fixed (X:=X) True)
  | cons i l ih => exact ((p i).andS ih).equiv (by simp)
theorem every [Fintype A] {R : X → Coloring → A → Prop}
    (p : ∀ i, Spec (fun x v => R x v i)) : Spec (fun x v => ∀ i, R x v i) := by
  classical
  exact (allList (Finset.univ : Finset A).toList (fun i x v => R x v i) p).equiv (by simp)
theorem someList (l : List A) (a : A → X → Bits) (p : ∀ i, Fast (a i)) :
    ∃ f : X → Clause, Fast f ∧ ∀ x v, satC v (f x) ↔ ∃ i∈l, v (a i x)=true := by
  induction l with
  | nil => exact ⟨_,const [],by simp⟩
  | cons i l ih =>
    obtain ⟨f,h,e⟩ := ih
    exact ⟨_,((p i).pair (const true)).push h,fun x v => by simp [e]⟩
theorem pick [Fintype A] {a : X → A → Bits} (p : ∀ i, Fast (fun x => a x i)) :
    Spec (fun x v => ∃ i, v (a x i)=true) := by
  classical
  obtain ⟨f,h,e⟩ := someList (Finset.univ : Finset A).toList (fun i x => a x i) p
  exact ⟨_,h.one,fun x v => by simp [e]⟩

theorem times {n : X → Nat} {R : X → Coloring → Nat → Prop} (h : Fast n)
    (p : Spec (fun z : X × Nat => fun v => R z.1 v z.2)) :
    Spec (fun x v => ∀ j, j<n x → R x v j) := by
  obtain ⟨f,r,e⟩ := p
  refine ⟨fun x => (List.range (n x)).flatMap (fun j => f (x,j)),h.upto.bind r,?_⟩
  intro x v;simp [e]
end Spec
end ClassicalTM
