import Paper.TreeReduction
namespace BitModel
open QP QP.Gadget Fast
set_option autoImplicit false

abbrev Lit := Bits × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause
def satC (v : Bits → Bool) (c : Clause) := ∃ u ∈ c, v u.1 = u.2
def models (v : Bits → Bool) (f : CNF) := ∀ c ∈ f, satC v c
def Sat (f : CNF) := ∃ v, models v f

-- [] is the common false vertex. All other vertices consist of a
-- polarity followed by an identifier. The fixed pair for [] ensures
-- the family is nonempty even when no variable occurs.
def vertices (f : CNF) := [] :: f.flatten.map Prod.fst
def pairEdge (x : Bits) : List Bits := [true::x,false::x]
def clauseEdge (c : Clause) := uniq ([] :: c.map (fun u => u.2::u.1))
def family (f : CNF) : Family := uniq ((vertices f).map pairEdge ++ f.map clauseEdge)

theorem family_well (f : CNF) : Well (family f) := by
  refine ⟨?_,unique _,?_⟩
  · have : pairEdge [] ∈ family f := by simp [family,vertices]
    intro e;rw [e] at this;cases this
  · intro e he
    simp only [family,in_uniq,List.mem_append,List.mem_map] at he
    rcases he with ⟨x,_,rfl⟩|⟨c,_,rfl⟩
    · simp [pairEdge]
    · have : [] ∈ clauseEdge c := by simp [clauseEdge]
      exact ⟨(fun h => by rw [h] at this;cases this),unique _⟩

theorem split_colors (F : Family) (p : Bits → Bool) :
    Splits F p ↔ ∀ e∈F, ∀ b : Bool, ∃ x∈e, p x=b := by
  constructor
  · intro h e i b;cases b
    · apply Classical.byContradiction
      intro g
      apply h.2
      refine ⟨e,i,fun x j => ?_⟩
      cases k : p x
      · exact (g ⟨x,j,k⟩).elim
      · rfl
    · exact h.1 e i
  · intro h
    refine ⟨fun e i => h e i true,?_⟩
    rintro ⟨e,i,k⟩;obtain ⟨x,j,t⟩ := h e i false
    have := k x j;grind

theorem reduce_clauses (f : CNF) : Sat f ↔ ∃ p, Splits (family f) p := by
  constructor
  · rintro ⟨v,m⟩
    let p : Bits → Bool := fun l => match l with | [] => false | b::x => decide (v x=b)
    refine ⟨p,(split_colors _ _).mpr ?_⟩
    intro e i b
    simp only [family,in_uniq,List.mem_append,List.mem_map] at i
    rcases i with ⟨x,_,rfl⟩|⟨c,h,rfl⟩
    · cases b <;> cases e : v x <;> simp [pairEdge,p,e]
    · cases b
      · exact ⟨[],by simp [clauseEdge],rfl⟩
      · obtain ⟨⟨x,t⟩,a,k⟩ := m c h
        exact ⟨t::x,(in_uniq _ _).mpr (.tail _ (List.mem_map.mpr ⟨_,a,rfl⟩)),decide_eq_true k⟩
  · rintro ⟨p,h⟩
    rw [split_colors] at h
    let v := fun x => decide (p (true::x) ≠ p [])
    refine ⟨v,fun c i => ?_⟩
    have z : clauseEdge c ∈ family f :=
      (in_uniq _ _).mpr (List.mem_append_right _ (List.mem_map.mpr ⟨_,i,rfl⟩))
    obtain ⟨u,hu,e⟩ := h _ z (!p [])
    simp only [clauseEdge,in_uniq,List.mem_cons,List.mem_map] at hu
    rcases hu with rfl|⟨⟨x,t⟩,j,rfl⟩
    · simp at e
    have l : x ∈ vertices f := .tail _ (List.mem_map.mpr
      ⟨(x,t),List.mem_flatten.mpr ⟨_,i,j⟩,rfl⟩)
    have pair : pairEdge x ∈ family f :=
      (in_uniq _ _).mpr (List.mem_append_left _ (List.mem_map.mpr ⟨_,l,rfl⟩))
    have d := h _ pair (p [])
    refine ⟨(x,t),j,?_⟩
    simp [pairEdge] at d
    cases t <;> simp [v] at * <;> grind

theorem family_fast : Fast family := by
  have v : Fast vertices := (const []).push (input.join.liftMap input.fst)
  have p : Fast pairEdge := ((const true).push input).push ((const false).push input).one
  have c : Fast clauseEdge := ((const []).push (input.liftMap (input.snd.push input.fst))).nub
  exact ((v.liftMap p).cat (input.liftMap c)).nub
theorem compile_clauses {L : Lang} {f : Bits → CNF} (g : Fast f)
    (h : ∀ x, L x ↔ Sat (f x)) : Karp L splitLang :=
  ⟨_,store_fast.comp (family_fast.comp g),fun x =>
    (h x).trans ((reduce_clauses _).trans (split_store (family_well _)).symm)⟩

@[simp] theorem models_append (v : Bits → Bool) (f g : CNF) :
    models v (f++g) ↔ models v f ∧ models v g := by
  simp only [models,List.mem_append]
  exact ⟨fun h => ⟨fun c j => h c (.inl j),fun c j => h c (.inr j)⟩,
    fun h c j => j.elim (h.1 c) (h.2 c)⟩
@[simp] theorem models_bind {A : Type} (v : Bits → Bool) (l : List A) (f : A → CNF) :
    models v (l.flatMap f) ↔ ∀ i ∈ l, models v (f i) := by
  constructor
  · exact fun h i j c k => h c (List.mem_flatMap.mpr ⟨_,j,k⟩)
  · intro h c k; obtain ⟨i,j,q⟩ := List.mem_flatMap.mp k;exact h i j c q
@[simp] theorem models_single (v : Bits → Bool) (c : Clause) :
    models v [c] ↔ satC v c := by simp [models]
@[simp] theorem sat_cons (v : Bits → Bool) (x : Bits) (b : Bool) (c : Clause) :
    satC v ((x,b)::c) ↔ v x=b ∨ satC v c := by simp [satC]
@[simp] theorem sat_empty (v : Bits → Bool) : ¬satC v [] := by simp [satC]
end BitModel
