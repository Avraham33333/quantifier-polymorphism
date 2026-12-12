import Paper.PrefixProgram

/-! The word-machine version of Proposition 10. Time is the number of
iterations of tick, starting with an already supplied explicit input.
The theorem is uniform over all layouts representing that input. -/
namespace QP.RAM
set_option autoImplicit false
variable {A : Type}

-- Initial layouts exist. A dense layout stores two words per letter,
-- node and edge, plus the two pairs connecting word, cutoff and root.
def layout (h : Heap A) : Val A → Heap A × Slot A
  | .data d => (h,.data d)
  | .pair x y =>
    let p := layout h x
    let q := layout p.1 y
    (store (store q.1 p.2) q.2,.ptr q.1.next)

theorem layout_ok (v : Val A) (h : Heap A) :
    let s := layout h v
    Ext h s.1 ∧ Rep s.1 s.2 v ∧ s.1.next = h.next + words v := by
  induction v generalizing h with
  | data d => exact ⟨same h,.data _,rfl⟩
  | pair l r il ir =>
    obtain ⟨p,q,a⟩ := il h
    obtain ⟨d,e,b⟩ := ir (layout h l).1
    rw [layout]
    exact ⟨later (later p d) (later (fresh _ _) (fresh _ _)),
      allocate (keep d q) e,by dsimp only [store,words]; omega⟩

theorem context_words (w : Word) (r : Nat) :
    words (context (A:=A) w r) = 2*w.length+2 := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [context,List.map_cons,pack,List.foldr_cons,words,atom,List.length_cons] at *
    omega

theorem raw_words (w : Word) (t : Tree A) (ht : Proper w t) :
    words (raw t) = 2*(nodes w t+edges w t) := by
  induction w generalizing t with
  | nil =>
    rcases t with ⟨a,ts⟩
    change ts = [] at ht
    subst ts
    rw [raw_node]; rfl
  | cons c w ih =>
    rcases t with ⟨a,ts⟩
    have lists (xs : List (Tree A)) (hs : ∀ u ∈ xs, Proper w u) :
        words (pack (xs.map raw)) =
          2*((xs.map (nodes w)).sum+xs.length+(xs.map (edges w)).sum) := by
      induction xs with
      | nil => rfl
      | cons x us hu =>
        have k := ih x (hs x (by simp))
        have z := hu (fun u h => hs u (List.mem_cons_of_mem _ h))
        simp only [pack,List.map_cons,List.foldr_cons,words,List.sum_cons,List.length_cons] at z ⊢
        omega
    rw [Proper] at ht
    have z := lists ts ht.2
    rw [raw_node]
    simp only [words,lab,nodes,edges,Tree.kids]
    omega

def loadInput (w : Word) (r : Nat) (t : Tree A) := layout blank (input w r t)

theorem input_size (w : Word) (r : Nat) (t : Tree A) (ht : Proper w t) :
    let s := loadInput w r t
    Rep s.1 s.2 (input w r t) ∧ s.1.next = 2*Cost.inputSize w t + 4 := by
  obtain ⟨_,a,b⟩ := layout_ok (input w r t) blank
  refine ⟨a,?_⟩
  rw [input,words,context_words,raw_words w t ht] at b
  dsimp only [loadInput,Cost.inputSize,input,blank] at b ⊢
  omega

theorem unique_rep {h : Heap A} {a : Slot A} {u v : Val A}
    (p : Rep h a u) (q : Rep h a v) : u = v := by
  induction p generalizing v with
  | data d => cases q; rfl
  | pair _ _ _ il ir =>
    cases q with
    | pair _ l r => rw [il l,ir r]

theorem data_ok {h : Heap A} {a : Slot A} {x : Scalar A} (p : Rep h a (.data x)) :
    a = .data x := by cases p; rfl

-- The machine has no instrumentation field. Its state is
-- obtained by actually iterating a fixed transition function.
def execute (h : Heap A) (a : Slot A) (j : Nat) :=
  run (tick (code program)) j (start program .boot h a)

theorem resources (h : Heap A) (a : Slot A) (j : Nat) :
    let s := execute h a j
    s.temp.length ≤ 55 ∧ s.mem.next ≤ h.next + j := by
  have e := bounds block_bound (start program .boot h a) (by exact block_bound .boot) j
  exact ⟨Nat.le_trans (Nat.le_add_left _ _) e.1,e.2⟩

theorem instruction_bound (w : Word) (r : Nat) (t : Tree A) (hr : r ≤ w.length)
    {h : Heap A} {a : Slot A} (enc : Rep h a (input w r t)) :
    ∃ j ≤ 330*(Cost.algorithm w r t).ticks,
      let s := execute h a j
      s.code = [] ∧ s.temp = [] ∧ Rep s.mem s.root (output (Cost.algorithm w r t).val) := by
  obtain ⟨k,b,d,j,bj,stop⟩ := simulate block_bound (passes w r t hr) enc
  refine ⟨j,by omega,?_⟩
  unfold execute
  rw [stop]
  exact ⟨rfl,rfl,d⟩

def Valid (t : Tree A) (w : Word) (r : Nat) :=
  ∀ f : List A → Prop, QP.run (treeScope t) w true (fun xs => f (xs.take r)) →
    QP.run (treeScope t) w false (fun xs => f (xs.take r))

theorem valid_iff (t : Tree A) (w : Word) (r : Nat) :
    Valid t w r ↔ ¬ Can (treeScope t) w r := by
  constructor
  · rintro h ⟨f,p,q⟩
    exact q (h f p)
  · intro h f p
    exact Classical.byContradiction (fun q => h ⟨f,p,q⟩)

-- The conclusion refers only to the instruction machine, the paper's
-- input size, unrestricted prefix predicates and the returned marks.
theorem proposition10 (w : Word) (r : Nat) (t : Tree A) (ht : Proper w t) (hr : r ≤ w.length)
    {h : Heap A} {a : Slot A} (enc : Rep h a (input w r t)) :
    ∃ j ≤ 3960*(w.length + nodes w t + edges w t),
      let s := execute h a j
      s.code = [] ∧ s.temp = [] ∧
      ∃ (fail : Bool) (marks : Tree (A × Bool)),
        Rep s.mem s.root (output (fail,marks)) ∧
        load s.mem false s.root = .data (.tag (.bit fail)) ∧
        (fail=false ↔ Valid t w r) ∧
        (fail=true ↔ Gap (treeScope t) w (fun xs => Reads marks (xs.take r) true)) := by
  obtain ⟨j,bj,stop,empty,rep⟩ := instruction_bound w r t hr enc
  obtain ⟨b,y,z⟩ := Cost.returned r (covered ht) hr
  unfold Cost.inputSize at b
  let out := (Cost.algorithm w r t).val
  refine ⟨j,by omega,stop,empty,out.1,out.2,rep,?_,?_,z⟩
  · have hb := read_ok rep false
    change Rep _ _ (.data (.tag (.bit out.1))) at hb
    exact data_ok hb
  · rw [valid_iff,← y]
    exact Bool.eq_false_iff

end QP.RAM
