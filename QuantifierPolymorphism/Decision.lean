import QuantifierPolymorphism.Tables
import QuantifierPolymorphism.Modal
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false
variable {A : Type}

/-- Evaluate one explicit tree with shared bits at equal final labels. -/
def test : Word → Bool → Tree A → (A → Bool) → Bool
  | [], _, t, p => p t.val
  | c::w, b, t, p => foldQ (mode b c) t.kids (fun s => test w b s p)
def separates (w : Word) (t : Tree A) (p : A → Bool) :=
  test w true t p && !test w false t p

theorem sat {G : Scope A} {w : Word} {t : Tree A} (h : Covers G w t)
    (b : Bool) (p : A → Bool) :
    test w b t p=true ↔ run G w b (finalP t.val (fun a => p a=true)) := by
  induction w generalizing G t with
  | nil => rfl
  | cons c w ih =>
    rw [Covers] at h
    rw [test,run_cons]
    apply foldQ_ok _ _ _ _ _ _ h.1
    intro s hs
    have e : tailP (finalP t.val (fun a => p a=true)) s.val =
        finalP s.val (fun a => p a=true) := by funext l; cases l <;> rfl
    rw [e]; exact ih (h.2 s hs)
theorem sep_ok {G : Scope A} {w : Word} {t : Tree A} (h : Covers G w t)
    (p : A → Bool) :
    separates w t p=true ↔ Gap G w (finalP t.val (fun a => p a=true)) := by
  simp only [separates,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,sat h,Gap]

def labels : Word → Tree A → List A
  | [], t => [t.val]
  | _::w, t => t.kids.flatMap (labels w)
def cones (b : Bool) : Word → Tree A → List (List A)
  | [], t => [[t.val]]
  | c::w, t => if mode b c=b then [labels (c::w) t] else t.kids.flatMap (cones b w)

theorem test_side (w : Word) (b : Bool) (t : Tree A) (c : Role) (p : A → Bool) :
    test (c::w) b t p=b ↔
    if mode b c=b then ∀ u∈t.kids, test w b u p=b else ∃ u∈t.kids, test w b u p=b := by
  cases c <;> cases b <;> simp [test,mode,foldQ,List.all_eq_true,List.any_eq_true,
    Classical.not_forall]

theorem pure_labels {b : Bool} {w : Word} (t : Tree A) (p : A → Bool) (h : pureBlock b w) :
    test w b t p=b ↔ ∀ x ∈ labels w t, p x=b := by
  induction w generalizing t with
  | nil => simp [test,labels]
  | cons c w ih =>
    simp [pureBlock] at h
    rw [test_side,if_pos h.1]
    simp only [labels,List.mem_flatMap,ih _ h.2]
    exact ⟨fun f _ ⟨s,j,i⟩ => f s j _ i,fun f s j x i => f x ⟨s,j,i⟩⟩

theorem alternatives {b : Bool} {w : Word} (t : Tree A) (p : A → Bool) (h : block b w) :
    test w b t p=b ↔ ∃ l ∈ cones b w t, ∀ x ∈ l, p x=b := by
  induction w generalizing t with
  | nil => simp [test,cones]
  | cons c w ih =>
    by_cases e : mode b c=b
    · have k : pureBlock b (c::w) := by
        intro d hd
        cases b <;> cases c <;> cases d <;>
          simp [block,mode,LAlt,RAlt,sub2] at * <;> grind
      simp [cones,e,pure_labels t p k]
    · have h' : block b w := by
        cases b <;> simp [block,LAlt,RAlt,sub2] at * <;> grind
      rw [test_side,if_neg e,cones,if_neg e]
      simp only [ih _ h',List.mem_flatMap]
      constructor
      · rintro ⟨s,j,l,i,u⟩; exact ⟨l,⟨s,j,i⟩,u⟩
      · rintro ⟨l,⟨s,j,i⟩,u⟩; exact ⟨s,j,l,i,u⟩

theorem tmono {b : Bool} {w : Word} {t : Tree A} {p q : A → Bool}
    (h : ∀ x ∈ labels w t, p x=b → q x=b) (g : test w b t p=b) : test w b t q=b := by
  induction w generalizing t with
  | nil => exact h t.val (by simp [labels]) g
  | cons c w ih =>
    have aux (s) (hs : s∈t.kids) :=
      ih (t:=s) (fun x hx => h x (List.mem_flatMap.mpr ⟨s,hs,hx⟩))
    rw [test_side] at g ⊢
    split <;> rename_i h' <;> simp only [h',if_true,if_false] at g
    · exact fun s hs => aux s hs (g s hs)
    · obtain ⟨s,j,i⟩ := g; exact ⟨s,j,aux s j i⟩

theorem sep_side (w : Word) (t : Tree A) (p : A → Bool) (b : Bool) :
    separates w t p=true ↔ test w b t p=b ∧ test w (!b) t p=(!b) := by
  cases b <;> simp [separates,and_comm]

variable [DecidableEq A]
def candidate (b : Bool) (l : List A) (x : A) := if x∈l then b else !b
def scan (w : Word) (t : Tree A) (b : Bool) :=
  (cones b w t).any (fun l => separates w t (candidate b l))
theorem scan_ok {w : Word} (t : Tree A) (b : Bool) (h : block b w) :
    scan w t b=true ↔ ∃ p, separates w t p=true := by
  rw [scan,List.any_eq_true]
  constructor
  · rintro ⟨_,_,g⟩; exact ⟨_,g⟩
  · rintro ⟨p,g⟩
    obtain ⟨u,v⟩ := (sep_side w t p b).mp g
    obtain ⟨l,j,k⟩ := (alternatives t p h).mp u
    refine ⟨l,j,(sep_side _ _ _ b).mpr ⟨(alternatives _ _ h).mpr ⟨l,j,?_⟩,tmono ?_ v⟩⟩
    · intro x hx; simp [candidate,hx]
    · intro x _ hx
      unfold candidate; split
      · rename_i i; have := k x i; grind
      · rfl

def checkEasy (w : Word) (t : Tree A) :=
  if Triple w then (scan w t true || scan w t false)
  else separates w t (fun _ => true) || separates w t (fun _ => false)

theorem easy_decision {G : Scope A} {w : Word} {t : Tree A} (hc : Covers G w t)
    (h : ¬Hard w) : checkEasy w t=true ↔ ∃ p, separates w t p=true := by
  rw [checkEasy]; split
  · rename_i u
    rw [Bool.or_eq_true]
    constructor
    · rintro (l|l) <;> rw [scan,List.any_eq_true] at l <;>
        obtain ⟨_,_,g⟩ := l <;> exact ⟨_,g⟩
    · intro g
      by_cases hl : LAlt w
      · exact .inr ((scan_ok t false (fun hr => h ⟨u,hl,hr⟩)).mpr g)
      · exact .inl ((scan_ok t true hl).mpr g)
  · rename_i u
    rw [Bool.or_eq_true]
    constructor
    · rintro (l|l) <;> exact ⟨_,l⟩
    · rintro ⟨p,g⟩
      simp only [sep_ok hc,finalP,Bool.false_eq_true] at *
      exact constants u g

theorem bounded {B : Type} {f g : B → Nat} (ts : List B)
    (h : ∀ t, f t ≤ g t) : (ts.map f).sum ≤ (ts.map g).sum := by
  induction ts with
  | nil => simp
  | cons a ts ih => simp only [List.map_cons,List.sum_cons]; exact Nat.add_le_add (h a) ih

theorem below_sum {B : Type} (f : B → Nat) {x : B} {ts : List B} (hx : x∈ts) :
    f x ≤ (ts.map f).sum := by
  induction ts with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|i
    · omega
    · have := ih i; omega

omit [DecidableEq A] in
theorem label_bound (w : Word) (t : Tree A) : (labels w t).length ≤ nodes w t := by
  induction w generalizing t with
  | nil => simp [labels,nodes]
  | cons c w ih =>
    rw [labels,nodes,List.length_flatMap]
    exact Nat.le_trans (bounded _ ih) (by omega)
omit [DecidableEq A] in
theorem cone_bounds (b : Bool) (w : Word) (t : Tree A) :
    (cones b w t).length ≤ nodes w t ∧ ∀ l ∈ cones b w t, l.length ≤ nodes w t := by
  induction w generalizing t with
  | nil => simp [cones,nodes]
  | cons c w ih =>
    rw [cones]; split
    · simp only [List.length_cons,List.length_nil,List.mem_singleton]
      exact ⟨by rw [nodes]; omega,by rintro _ rfl; exact label_bound _ _⟩
    · rw [List.length_flatMap,nodes]
      refine ⟨Nat.le_trans (bounded _ (fun u => (ih u).1)) (by omega),?_⟩
      intro l hl
      obtain ⟨s,j,i⟩ := List.mem_flatMap.mp hl
      have := below_sum (nodes w) j
      have := (ih s).2 _ i
      omega

def certificate (w : Word) (t : Tree A) (l : List A) := separates w t (candidate true l)
theorem certifies (w : Word) (t : Tree A) :
    (∃ p, separates w t p=true) ↔
    ∃ l : List A, l.length ≤ nodes w t ∧ certificate w t l=true := by
  refine ⟨?_,fun ⟨_,_,g⟩ => ⟨_,g⟩⟩
  rintro ⟨p,h⟩
  let l := (labels w t).filter p
  have e (x) (i : x ∈ labels w t) : candidate true l x = p x := by
    cases g : p x <;> simp [candidate,l,i,g]
  refine ⟨l,Nat.le_trans (List.length_filter_le ..) (label_bound _ _),?_⟩
  rw [certificate,sep_side _ _ _ true]
  rw [sep_side _ _ _ true] at h
  exact ⟨tmono (fun x i => by rw [e x i]; exact id) h.1,
    tmono (fun x i => by rw [e x i]; exact id) h.2⟩

-- Charge a full traversal of both sides and a list search of length at
-- most N even at internal nodes. A traversal uses one node visit per
-- record and edge traversal charges included in the constant per record.
def verifyCost (n : Nat) := 2*n*(1+n)
def scanCost (w : Word) (t : Tree A) :=
  let n := nodes w t
  2*n*(1+n) + ((cones true w t).length+(cones false w t).length+2)*verifyCost n

omit [DecidableEq A] in
theorem polynomial (w : Word) (t : Tree A) :
    scanCost w t ≤ (2*nodes w t+3)*verifyCost (nodes w t) := by
  have l := (cone_bounds true w t).1
  have r := (cone_bounds false w t).1
  unfold scanCost
  let n := nodes w t
  have h := Nat.mul_le_mul_right (verifyCost n)
    (show (cones true w t).length+(cones false w t).length+2 ≤ 2*n+2 by unfold n; omega)
  change verifyCost n + _ ≤ (2*n+2+1)*verifyCost n
  rw [Nat.succ_mul (2*n+2),Nat.add_comm]
  exact Nat.add_le_add_right h _

omit [DecidableEq A] in
theorem final_value {G : Scope A} {w : Word} {t : Tree A} (hc : Covers G w t) :
    (∃ P : A → Prop, Gap G w (finalP t.val P)) ↔ ∃ p, separates w t p=true := by
  constructor
  · classical
    rintro ⟨P,g⟩
    refine ⟨fun x => decide (P x),(sep_ok hc _).mpr ?_⟩
    simpa using g
  · rintro ⟨p,g⟩; exact ⟨_,(sep_ok hc _).mp g⟩
end QP
