import Paper.One
namespace Verification
open FirstOrder Language Structure DescriptiveComplexity QP
set_option autoImplicit false
noncomputable section
variable {A I : Type}

open Classical
variable [Language.qpTree.Structure A] [Finite A]

/-- Enumerate the child pointers of a record in any fixed order. -/
def kids (x : A) : List A :=
  let := Fintype.ofFinite A
  (Finset.univ.filter (QTArc x)).toList

@[simp] theorem eligible (x y : A) : y ∈ kids x ↔ QTArc x y := by
  unfold kids
  simp

theorem distinct (x : A) : (kids x).Nodup := by
  unfold kids
  exact Finset.nodup_toList _

def decode : Word → A → QP.Tree A
  | [], x => .node x []
  | _::w,x => .node x ((kids x).map (decode w))

@[simp] theorem name_eq (w : Word) (x : A) : (decode w x).val=x := by cases w <;> rfl

theorem proper (w : Word) (x : A) : Proper w (decode w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    rw [Proper,decode,QP.Tree.kids]
    constructor
    · simpa [List.map_map,Function.comp_def] using distinct x
    · intro t h
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
      exact ih y

theorem readTable (w : Word) (b : Bool) (x : A) (p : A → Bool) :
    test w b (decode w x) p=true ↔ modal QTArc w b x (fun y => p y=true) := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    rw [test,decode,QP.Tree.kids,mcons]
    apply foldQ_ok (v:=QP.Tree.val)
    · intro y; simp
    · intro s h
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
      rw [name_eq,ih]

theorem sameGap (w : Word) (x : A) :
    Bad w (decode w x) ↔ ¬Valid QTArc w x := by
  have no (z : Bool) : z=false ↔ ¬z=true := by cases z <;> decide
  simp only [Bad,sep_side _ _ _ true, Bool.not_true, no,readTable,
    Valid,Classical.not_not,Fails]
  constructor
  · rintro ⟨p,a,b⟩; exact ⟨_,a,b⟩
  · rintro ⟨p,a,b⟩
    exact ⟨fun t => decide (p t), by simpa using a,by simpa using b⟩

theorem tableMeaning (w : Word) (x : A) (h : ∀ y, QTMark y ↔ y=x) :
    validity w A ↔ ¬∃ P : A → Prop, Gap (treeScope (decode w x)) w (finalP x P) := by
  have k := final_value (covered (proper w x))
  rw [name_eq] at k
  change (¬∃ y : A, QTMark y ∧ ¬Valid QTArc w y) ↔ _
  simp only [h,exists_eq_left,k]
  exact (not_congr (sameGap w x)).symm

theorem onlyOne (xs : List I) (u : I) (p : I → Nat) (d : xs.Nodup)
    (h : u∈xs) (v : p u=1) (s : ∀ y∈xs, y≠u → p y=0) : (xs.map p).sum=1 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.nodup_cons] at d
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with a|a
    · subst x
      have z : (xs.map p).sum=0 := by
        apply Gadget.zero_total
        intro y hy
        exact s y (.tail _ hy) (by intro e; exact d.1 (e ▸ hy))
      rw [v,z,Nat.add_zero]
    · have z := s x (.head _) (by rintro rfl; exact d.1 a)
      rw [z,Nat.zero_add]
      exact ih d.2 a (fun y b => s y (.tail _ b))

theorem stopCount (w : Word) (x : A) (b : Bool)
    (h : Stops (fun _ : Unit => QTArc) (w.map fun _ => ()) x b) :
    deadEnds w (decode w x) = b.toNat := by
  induction w generalizing x b with
  | nil => have e : b=false := h; rw [e]; rfl
  | cons c w ih =>
    rw [deadEnds,decode,QP.Tree.kids,List.isEmpty_map,List.map_map]
    have used (z : A) (a : QTArc x z) : ¬(kids x).isEmpty=true := by
      have m := (eligible _ _).mpr a
      simp only [List.isEmpty_iff]
      intro e; simp [e] at m
    cases b
    · obtain ⟨⟨z,a⟩,g⟩ := h
      rw [ite_eq_right (used z a)]
      apply Gadget.zero_total
      exact fun y m => ih y false (g _ ((eligible x y).mp m))
    · rcases h with e|⟨z,a,k,g⟩
      · have no : kids x=[] := List.eq_nil_iff_forall_not_mem.mpr
          (fun y u => e y ((eligible x y).mp u))
        rw [no]; rfl
      · rw [ite_eq_right (used z a)]
        exact onlyOne _ z _ (distinct x) ((eligible x z).mpr a) (ih z true k)
          (fun y m n => ih y false (g y ((eligible x y).mp m) n))

theorem decoded_one (h : oneStop A) :
    ∃ t : QP.Tree A, Proper (base .first) t ∧ deadEnds (base .first) t=1 ∧
      (Counter (base .first) A ↔ Bad (base .first) t) := by
  obtain ⟨⟨o,d,r,_,_,_⟩,x,a,k⟩ := h
  obtain rfl := (r _).mp a
  refine ⟨_,proper (base .first) x,stopCount (base .first) x true k,?_⟩
  simp only [Counter,r,exists_eq_left,sameGap]
end
end Verification
