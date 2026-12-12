import QuantifierPolymorphism.Witness
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false
variable {A B : Type}

/-- A node stores its incoming label. The root label is ignored on nonempty words. -/
inductive Tree (A : Type) where
  | node (val : A) (kids : List (Tree A))
def Tree.val : Tree A → A | .node x _ => x
def Tree.kids : Tree A → List (Tree A) | .node _ ts => ts

def Covers (G : Scope A) : Word → Tree A → Prop
  | [], t => t.kids=[]
  | _::w, t =>
    (∀ x, G [] x ↔ ∃ s ∈ t.kids, s.val=x) ∧
    ∀ s ∈ t.kids, Covers (down G s.val) w s

def foldQ (u : Bool) (ts : List B) (p : B → Bool) :=
  if u then ts.all p else ts.any p
theorem foldQ_ok (u : Bool) (ts : List B) (p : B → Bool) (G : A → Prop)
    (q : A → Prop) (v : B → A) (e : ∀ x, G x ↔ ∃ s ∈ ts, v s=x)
    (h : ∀ s ∈ ts, p s=true ↔ q (v s)) :
    foldQ u ts p=true ↔ quant u G q := by
  cases u <;> simp only [foldQ,quant,if_true,Bool.false_eq_true,if_false,
    List.all_eq_true,List.any_eq_true]
  · constructor
    · rintro ⟨s,hs,g⟩; exact ⟨_,(e _).mpr ⟨_,hs,rfl⟩,(h _ hs).mp g⟩
    · rintro ⟨x,g,hx⟩
      obtain ⟨s,hs,rfl⟩ := (e _).mp g; exact ⟨_,hs,(h _ hs).mpr hx⟩
  · constructor
    · intro f x g
      obtain ⟨s,hs,rfl⟩ := (e _).mp g; exact (h _ hs).mp (f _ hs)
    · exact fun f s hs => (h _ hs).mpr (f _ ((e _).mpr ⟨_,hs,rfl⟩))

structure Row where
  tt : Bool
  tf : Bool
  ft : Bool
  ff : Bool
  gap : Bool
def Row.read (d : Row) (b k : Bool) :=
  if b then (if k then d.tt else d.tf) else (if k then d.ft else d.ff)
def Row.top (d : Row) := d.tt && !d.ft
def Row.ok (d : Row) (G : Scope A) (w : Word) (r : Nat) :=
  (∀ b k, d.read b k=true ↔ (closed b k w).holds G) ∧
  (d.gap=true ↔ (D w r).holds G)

abbrev Table (A : Type) := Tree (A × Row)
def stepRow (c : Role) (r : Nat) (ts : List (Table A)) : Row :=
  let f := fun b k => foldQ (mode b c) ts (fun t => t.val.2.read b k)
  let a := f true true
  let b := f true false
  let d := f false true
  let e := f false false
  let any := ts.any (fun t => t.val.2.gap)
  let all := ts.all (fun t => t.val.2.gap)
  let g := if r=0 then (a && !d) || (b && !e) else
    match c with | U => a && any | E => !e && any | C => all
  ⟨a,b,d,e,g⟩
def build : Word → Nat → Tree A → Table A
  | [], _, t => .node (t.val,⟨true,false,true,false,false⟩) []
  | c::w, r, t =>
    let ts := t.kids.map (build w (r-1))
    .node (t.val,stepRow c r ts) ts
def Checked (G : Scope A) (w : Word) (r : Nat) (t : Table A) : Prop :=
  t.val.2.ok G w r ∧ match w with
  | [] => True
  | _::v =>
    (∀ x, G [] x ↔ ∃ s ∈ t.kids, s.val.1=x) ∧
    ∀ s ∈ t.kids, Checked (down G s.val.1) v (r-1) s

theorem Checked.row {G : Scope A} {w : Word} {r : Nat} {t : Table A}
    (h : Checked G w r t) : t.val.2.ok G w r := by rw [Checked.eq_def] at h; exact h.1

theorem row_ok (c : Role) (w : Word) (r : Nat) (G : Scope A) (ts : List (Table A))
    (e : ∀ x, G [] x ↔ ∃ s ∈ ts, s.val.1=x)
    (h : ∀ s ∈ ts, s.val.2.ok (down G s.val.1) w (r-1)) :
    (stepRow c r ts).ok G (c::w) r := by
  have f (b k) : foldQ (mode b c) ts (fun t => t.val.2.read b k)=true ↔
      (closed b k (c::w)).holds G :=
    foldQ_ok _ _ _ _ _ _ e (fun s hs => (h s hs).1 b k)
  have m (u) : foldQ u ts (fun t => t.val.2.gap)=true ↔
      quant u (G []) (fun x => (D w (r-1)).holds (down G x)) :=
    foldQ_ok _ _ _ _ _ _ e (fun s hs => (h s hs).2)
  constructor
  · intro b k; cases b <;> cases k <;> exact f _ _
  · have a := m false
    have b := m true
    simp only [foldQ,Bool.false_eq_true,if_false,if_true] at a b
    cases r with
    | zero =>
      simp only [stepRow,if_true,D,sameBit,Test.holds,Bool.or_eq_true,Bool.and_eq_true,
        Bool.not_eq_true',Bool.eq_false_iff,ne_eq,f]
    | succ r =>
      simp only [Nat.succ_sub_one] at a b
      cases c <;> simp only [stepRow,Nat.succ_ne_zero,if_false,D,Test.holds,
        Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,f,a,b]

@[simp] theorem build_val (w : Word) (r : Nat) (t : Tree A) : (build w r t).val.1=t.val := by
  cases w <;> rfl
theorem build_ok {w : Word} {G : Scope A} {t : Tree A} (r : Nat) (h : Covers G w t) :
    Checked G w r (build w r t) := by
  induction w generalizing G r t with
  | nil =>
    cases r <;> simp [Checked,build,Tree.val,Row.ok,Row.read,D,Test.holds,sameBit,
      closed,constP] <;> intros <;> split <;> simp
  | cons c w ih =>
    rw [Covers] at h
    have e (x) : G [] x ↔ ∃ s ∈ t.kids.map (build w (r-1)), s.val.1=x := by
      rw [h.1]
      constructor
      · rintro ⟨s,hs,rfl⟩; exact ⟨_,List.mem_map_of_mem hs,build_val ..⟩
      · rintro ⟨_,h',eq⟩
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h'
        exact ⟨s,hs,by rwa [build_val] at eq⟩
    have g (s) (hs : s ∈ t.kids.map (build w (r-1))) :
        Checked (down G s.val.1) w (r-1) s := by
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
      rw [build_val]
      exact ih _ (h.2 u hu)
    rw [Checked]
    exact ⟨row_ok c w r G _ e (fun s hs => (g s hs).row),e,g⟩

def action (c : Role) (d b : Bool) : Bool :=
  match c with | U => !d || b | E => d && b | C => b

-- Two entries suffice for the inherited unary Boolean function.
abbrev Bits := Bool × Bool
def applyBits (p : Bits) (b : Bool) := if b then p.2 else p.1
def pass (p : Bits) (c : Role) (d : Bool) : Bits :=
  (applyBits p (action c d false),applyBits p (action c d true))
theorem compose (p : Bits) (c : Role) (d b : Bool) :
    applyBits (pass p c d) b=applyBits p (action c d b) := by cases b <;> rfl

def mark : Word → Nat → Bits → Table A → Tree (A × Bool)
  | _, 0, p, t => .node (t.val.1,applyBits p t.val.2.top) []
  | [], _+1, p, t => .node (t.val.1,applyBits p false) []
  | c::w, r+1, p, t =>
    .node (t.val.1,false) (t.kids.map (fun s => mark w r (pass p c s.val.2.gap) s))

def Reads (t : Tree (A × Bool)) : List A → Bool → Prop
  | [], b => t.val.2=b
  | x::xs, b => ∃ s ∈ t.kids, s.val.1=x ∧ Reads s xs b
@[simp] theorem mark_val (w : Word) (r : Nat) (p : Bits) (t : Table A) :
    (mark w r p t).val.1=t.val.1 := by cases w <;> cases r <;> rfl

theorem mark_ok {w : Word} {G : Scope A} {t : Table A} (xs : List A)
    (p : Bits) (b : Bool) (h : Checked G w xs.length t) (n : xs.length ≤ w.length) :
    Reads (mark w xs.length p t) xs b ↔
      Legal G xs ∧ ∃ k, (k=true ↔ (W w xs.length).holds G xs) ∧ applyBits p k=b := by
  induction xs generalizing G w t p with
  | nil =>
    have ht : t.val.2.top=true ↔ (W w 0).holds G [] := by
      simp only [Row.top,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
        W,Open.holds,sameBit,Test.holds]
      exact and_congr (h.row.1 true true) (not_congr (h.row.1 false true))
    simp only [Reads,List.length_nil,mark,Tree.val,Legal,true_and,← ht]
    exact ⟨fun e => ⟨_,Iff.rfl,e⟩,fun ⟨k,f,g⟩ => by rwa [Bool.eq_iff_iff.mpr f] at g⟩
  | cons x xs ih =>
    cases w with
    | nil => simp at n
    | cons c w =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at n
      rw [Checked] at h
      have a (s : Table A) (hs : s∈t.kids) (e : s.val.1=x) :
          Checked (down G x) w xs.length s := by rw [←e]; exact h.2.2 _ hs
      have kstep (s : Table A) (hs : s ∈ t.kids) (e : s.val.1=x) (k : Bool)
          (f : k=true ↔ (W w xs.length).holds (down G x) xs) :
          action c s.val.2.gap k=true ↔ (W (c::w) (x::xs).length).holds G (x::xs) := by
        have gap := (a s hs e).row.2
        cases c <;> simp only [List.length_cons,action,W,Open.holds,Bool.or_eq_true,
          Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq] <;> grind
      simp only [Reads,List.length_cons,mark,Tree.kids,List.mem_map,Legal]
      constructor
      · rintro ⟨_,⟨s,hs,rfl⟩,e,he⟩
        rw [mark_val] at e
        obtain ⟨l,k,f,u⟩ := (ih _ (a s hs e) n).mp he
        rw [compose] at u
        exact ⟨⟨(h.2.1 x).mpr ⟨s,hs,e⟩,l⟩,_,kstep s hs e k f,u⟩
      · rintro ⟨⟨gx,l⟩,k,f,u⟩
        obtain ⟨s,hs,e⟩ := (h.2.1 x).mp gx
        refine ⟨_,⟨s,hs,rfl⟩,by rw [mark_val,e],(ih _ (a s hs e) n).mpr ⟨l,?_⟩⟩
        classical
        let z := decide ((W w xs.length).holds (down G x) xs)
        have hz : z=true ↔ (W w xs.length).holds (down G x) xs := by simp [z]
        exact ⟨z,hz,by rw [compose,Bool.eq_iff_iff.mpr ((kstep s hs e z hz).trans f.symm),u]⟩

def nodes : Word → Tree A → Nat
  | [], _ => 1
  | _::w, t => 1+(t.kids.map (nodes w)).sum
def edges : Word → Tree A → Nat
  | [], _ => 0
  | _::w, t => t.kids.length+(t.kids.map (edges w)).sum

-- One charge per local record and per examined child in each pass.
-- Up to six Boolean scans and one map upwards, one map downwards.
def scans : Word → Nat → Tree A → Nat
  | [], _, _ => 2
  | _::w, r, t =>
    (2+7*t.kids.length + (if r=0 then 0 else t.kids.length)) +
    (t.kids.map (scans w (r-1))).sum

theorem overhead (w : Word) (r : Nat) (t : Tree A) :
    scans w r t ≤ 2*nodes w t + 8*edges w t := by
  induction w generalizing r t with
  | nil => simp [scans,nodes,edges]
  | cons c w ih =>
    have k (ts : List (Tree A)) : (ts.map (scans w (r-1))).sum ≤
        2*(ts.map (nodes w)).sum + 8*(ts.map (edges w)).sum := by
      induction ts with
      | nil => simp
      | cons a l hl =>
        simp only [List.map_cons,List.sum_cons]; have := ih (r-1) a; omega
    simp only [nodes,edges,scans]; have := k t.kids; split <;> omega

def solve (w : Word) (r : Nat) (t : Tree A) :=
  let tab := build w r t
  (tab.val.2.gap,mark w r (false,true) tab)

theorem prefix_algorithm {G : Scope A} {w : Word} {t : Tree A} (r : Nat)
    (h : Covers G w t) (n : r ≤ w.length) :
    ((solve w r t).1=true ↔ Can G w r) ∧
    (∀ xs, xs.length=r → (Reads (solve w r t).2 xs true ↔
      Legal G xs ∧ (W w r).holds G xs)) ∧
    ((solve w r t).1=true → Gap G w ((W w r).holds G)) ∧
    scans w r t ≤ 2*nodes w t + 8*edges w t := by
  have a := build_ok r h
  refine ⟨a.row.2.trans (fixed_pair G w r).1.symm,?_,
    fun g => gap_of_d (a.row.2.mp g),overhead w r t⟩
  rintro xs rfl
  rw [solve,mark_ok xs _ _ a n]
  apply and_congr_right
  intro _
  simp [applyBits]
end QP
