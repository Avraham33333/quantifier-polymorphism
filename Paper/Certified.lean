import Paper.ListMachine

namespace BitModel
set_option autoImplicit false
variable {A B C X : Type}
variable [SizeOf A] [SizeOf B] [SizeOf C] [SizeOf X]
variable [Physical.Wire A] [Physical.Wire B] [Physical.Wire C] [Physical.Wire X]

/-- Both an abstract charge bound and a polynomial finite-program realization
on the canonical wires. No arbitrary SizeOf instance is used as a bit encoding. -/
def Fast (f : A → B) := Physical.Real f ∧ ∃ t p, Runs f t ∧ Bound p ∧
  ∀ x, t x ≤ p (sizeOf x) ∧ sizeOf (f x) ≤ p (sizeOf x)

theorem Fast.input : Fast (fun x : A => x) :=
  ⟨Physical.Real.input,_,_,.input,.add (.num 1) .var,fun _ => ⟨Nat.le_refl _,Nat.le_add_left _ _⟩⟩
theorem Fast.const (b : B) : Fast (fun _ : A => b) :=
  ⟨Physical.Real.const _,_,_,.const b,.num (1+sizeOf b),fun _ => ⟨Nat.le_refl _,Nat.le_add_left _ _⟩⟩
theorem Fast.op {f : A → B} (a : Atom f) (w : Physical.Real f) {q} (b : Bound q)
    (h : ∀ x, sizeOf (f x) ≤ q (sizeOf x)) : Fast f := by
  have d : Bound (fun n => n+2) := .add .var (.num 2)
  exact ⟨w,_,_,.op a,.add (.mul (.mul d d) d) b,fun x =>
    ⟨Nat.add_le_add_left (h x) _,Nat.le_trans (h x) (Nat.le_add_left _ _)⟩⟩

theorem Fast.comp {f : A → B} {g : B → C} (G : Fast g) (F : Fast f) :
    Fast (fun x => g (f x)) := by
  obtain ⟨rf,s,p,a,b,c⟩ := F
  obtain ⟨rg,t,q,d,e,h⟩ := G
  refine ⟨Physical.Real.comp rg rf,_,_,.seq a d,.add (.add (.num 1) b) (e.sub b),fun x => ?_⟩
  have l := c x
  have m := h (f x)
  have r := e.mono l.2
  dsimp only; omega

theorem Fast.pair {f : A → B} {g : A → C} (F : Fast f) (G : Fast g) :
    Fast (fun x => (f x,g x)) := by
  obtain ⟨rf,s,p,a,b,c⟩ := F
  obtain ⟨rg,t,q,d,e,h⟩ := G
  refine ⟨Physical.Real.pair rf rg,_,_,.pair a d,.add (.add (.num 1) b) e,fun x => ?_⟩
  have := c x
  have := h x
  simp only [Prod.mk.sizeOf_spec]; omega

omit [Physical.Wire A] in
theorem sum_bound {f : A → Nat} (l : List A) (k : Nat) (h : ∀ a ∈ l, f a ≤ k) :
    (l.map f).sum ≤ sizeOf l*k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.cons.sizeOf_spec,Nat.add_mul,Nat.one_mul]
    have := ih (fun x e => h x (.tail _ e))
    have := h a (.head _); omega

omit [Physical.Wire A] [Physical.Wire B] in
theorem map_bound (f : A → B) (l : List A) (k : Nat) (h : ∀ a ∈ l, sizeOf (f a) ≤ k) :
    sizeOf (l.map f) ≤ 1 + sizeOf l * (1+k) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.cons.sizeOf_spec,Nat.add_mul,Nat.one_mul]
    have := ih (fun x e => h x (.tail _ e))
    have := h a (.head _); omega

theorem Fast.each {f : A → List B} {g : A × B → C} (F : Fast f) (G : Fast g) :
    Fast (fun x => (f x).map (fun y => g (x,y))) := by
  obtain ⟨rf,s,p,a,b,c⟩ := F
  obtain ⟨rg,t,q,d,e,h⟩ := G
  have eq := e.sub (Bound.add (.add (.num 1) .var) b)
  refine ⟨Physical.Real.each rf rg,_,_,.each a d,.add (.add (.num 1) b)
    (.mul b (.add (.add (.num 1) .var) eq)),fun x => ?_⟩
  let k := q (1+sizeOf x+p (sizeOf x))
  have l := c x
  have u (y) (i : y ∈ f x) : t (x,y) ≤ k ∧ sizeOf (g (x,y)) ≤ k := by
    have m := Nat.le_trans (Nat.le_of_lt (List.sizeOf_lt_of_mem i)) l.2
    have r : sizeOf (x,y) ≤ 1 + sizeOf x + p (sizeOf x) := by
      simp only [Prod.mk.sizeOf_spec]; omega
    exact ⟨Nat.le_trans (h _).1 (e.mono r),Nat.le_trans (h _).2 (e.mono r)⟩
  dsimp only
  constructor
  · apply Nat.add_le_add (Nat.add_le_add_left l.1 _)
    exact Nat.le_trans (sum_bound _ (1+sizeOf x+k) (fun y i =>
      Nat.add_le_add_left (u y i).1 _)) (Nat.mul_le_mul_right _ l.2)
  · refine Nat.le_trans (map_bound (fun y => g (x,y)) _ k (fun y i => (u y i).2)) ?_
    exact Nat.add_le_add (Nat.le_add_right _ _) (Nat.mul_le_mul l.2
      (Nat.add_le_add_right (Nat.le_add_right _ _) _))
end BitModel
