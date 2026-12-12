import Paper.BitTheorem
namespace BitModel.Graph
open QP Verification FirstOrder Language
set_option autoImplicit false
noncomputable section
variable {A : Type} [Language.qpTree.Structure A]

/-- A named adjacency table need not give names to other isolated
vertices. No ordering or closure of a graph under reachability is assumed. -/
def realizes (F : Table) (f : A → Bits) :=
  ∀ a y, rel F (f a) y ↔ ∃ b, QTArc a b ∧ f b=y

theorem transport {F : Table} {f : A → Bits} (h : realizes F f)
    (w : Word) (x : A) (P : Bits → Prop) (b : Bool) :
    modal QTArc w b x (P ∘ f) ↔ modal (rel F) w b (f x) P := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    rw [mcons,mcons]
    cases mode b c
    · simp only [quant,Bool.false_eq_true,ite_false,h x,ih]
      constructor
      · rintro ⟨a,e,k⟩;exact ⟨_,⟨_,e,rfl⟩,k⟩
      · rintro ⟨_,⟨a,e,rfl⟩,k⟩;exact ⟨_,e,k⟩
    · simp only [quant,ite_true,h x,ih]
      constructor
      · rintro k _ ⟨a,e,rfl⟩;exact k a e
      · exact fun k a e => k _ ⟨a,e,rfl⟩

theorem validity_bits [Finite A] [Nonempty A] (o : A) (root : ∀ x, QTMark x ↔ x=o)
    (F : Table) (f : A → Bits) (inj : Function.Injective f) (h : realizes F f) (w : Word) :
    validity w A ↔ accepts w (toTree w (serialize (F,f o))) := by
  rw [forward]
  change (¬∃ x, QTMark x ∧ ¬Valid QTArc w x) ↔ Valid (rel F) w (f o)
  simp only [root,exists_eq_left,Classical.not_not,Valid,Fails]
  apply not_congr
  constructor
  · rintro ⟨Q,a,b⟩
    let P : Bits → Prop := fun y => ∃ x, f x = y ∧ Q x
    have e : P ∘ f = Q := by funext x; simp [P,inj.eq_iff]
    rw [← e] at a b
    exact ⟨_,(transport h _ _ _ _).mp a,mt (transport h _ _ _ _).mpr b⟩
  · rintro ⟨P,a,b⟩
    exact ⟨_,(transport h _ _ _ _).mpr a,mt (transport h _ _ _ _).mp b⟩

/-- Every finite structure can be named by distinct bit strings. -/
theorem named [Finite A] : ∃ (F : Table) (f : A → Bits),
    Function.Injective f ∧ realizes F f := by
  classical
  let := Fintype.ofFinite A
  let f := fun x : A => Tape.unary ((Fintype.equivFin A) x).val
  have i : Function.Injective f := fun x y e =>
    (Fintype.equivFin A).injective (Fin.ext (Tape.unary_inj.mp e))
  let F := (Finset.univ : Finset A).toList.map (fun a => (f a,(Verification.kids a).map f))
  refine ⟨F,f,i,fun x y => ?_⟩
  unfold rel
  constructor
  · rintro ⟨l,m,k⟩
    obtain ⟨a,_,e⟩ := List.mem_map.mp m
    simp only [Prod.mk.injEq,i.eq_iff] at e
    obtain ⟨rfl,rfl⟩ := e
    simpa [eligible] using List.mem_map.mp k
  · rintro ⟨b,k,rfl⟩
    exact ⟨_,List.mem_map.mpr ⟨x,by simp,rfl⟩,
      List.mem_map.mpr ⟨b,(eligible _ _).mpr k,rfl⟩⟩

def universeOf (z : Table × Bits) := z.2 :: z.1.flatMap (fun a => a.1::a.2)
abbrev Vertex (z : Table × Bits) := {v : Bits // v∈universeOf z}
instance finiteVertices (z : Table × Bits) : Finite (Vertex z) :=
  (List.finite_toSet (universeOf z)).to_subtype
instance nonemptyVertices (z : Table × Bits) : Nonempty (Vertex z) :=
  ⟨⟨z.2,.head _⟩⟩
instance structureOf (z : Table × Bits) : Language.qpTree.Structure (Vertex z) where
  RelMap {n} R v := match n,R with
    | _,.mark => (v 0).val=z.2
    | _,.arc => rel z.1 (v 0).val (v 1).val

theorem vertex_meaning (w : Word) (z : Table × Bits) :
    validity w (Vertex z) ↔ Valid (rel z.1) w z.2 := by
  let o : Vertex z := ⟨z.2,.head _⟩
  have r : realizes (A:=Vertex z) z.1 Subtype.val := by
    intro a y
    constructor
    · rintro ⟨l,e,i⟩
      have m : y∈universeOf z := .tail _ (List.mem_flatMap.mpr ⟨_,e,.tail _ i⟩)
      exact ⟨⟨y,m⟩,show rel z.1 a.val y from ⟨l,e,i⟩,rfl⟩
    · rintro ⟨b,h,rfl⟩;exact h
  have root : ∀ x, QTMark x ↔ x=o := fun x => show x.val=o.val ↔ x=o from Subtype.ext_iff.symm
  exact (validity_bits o root _ _ Subtype.val_injective r w).trans (forward w z)

theorem tree_to_structure (w : Word) (n : w≠[]) (s : Bits) (h : checked w s=true) :
    accepts w s ↔ validity w (Vertex (readRows (toGraph w s))) :=
  (backward _ n _ h).trans (vertex_meaning _ _).symm
end
end BitModel.Graph
