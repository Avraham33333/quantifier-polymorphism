import QuantifierPolymorphism.Tables

/- A costed evaluator for the unit-cost model of Section 6. A node id, a
   child-list pointer, a remaining depth, a word pointer and a label fit in
   one word each. The fixed records (a row, a pair of bits) have constant size.
   Each nonrecursive transition below is one unit, including its bounded
   field accesses, arithmetic, branches and record construction. The total
   counter is instrumentation. No operation on an unbounded list is atomic. -/
namespace QP.Cost
open QP.Role
set_option autoImplicit false
variable {A B : Type}

structure Run (A : Type) where
  val : A
  ticks : Nat

/-- Invoke the callback once per child. Include the empty-list test. -/
def collect (f : A → Run B) : List A → Run (List B)
  | [] => ⟨[],1⟩
  | x::xs =>
    let a := f x
    let b := collect f xs
    ⟨a.val::b.val,1+a.ticks+b.ticks⟩

theorem mapped (xs : List A) (f : A → Run B) (g : A → B) (h : ∀ x, (f x).val=g x) :
    (collect f xs).val=xs.map g := by
  induction xs <;> simp_all [collect]

theorem paid (xs : List A) (f : A → Run B) (k : Nat) (n e : A → Nat)
    (h : ∀ x, (f x).ticks ≤ k*(n x + e x)) :
    (collect f xs).ticks ≤ 1+xs.length+k*((xs.map n).sum+(xs.map e).sum) := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    have t := h x
    simp only [collect,List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega

/-- Each scan reads one fixed Boolean field per child. -/
inductive Field where
  | bit (b k : Bool)
  | gap

def Field.get (f : Field) (t : Table A) := match f with
  | .bit b k => t.val.2.read b k
  | .gap => t.val.2.gap

def scan (u : Bool) (f : Field) : List (Table A) → Run Bool
  | [] => ⟨u,1⟩
  | t::ts =>
    let z := scan u f ts
    let b := f.get t
    ⟨if u then b && z.val else b || z.val, 1+z.ticks⟩

theorem scan_eq (u : Bool) (f : Field) (ts : List (Table A)) :
    scan u f ts=⟨foldQ u ts f.get,ts.length+1⟩ := by
  induction ts with
  | nil => cases u <;> rfl
  | cons t ts ih => rw [scan, ih]; cases u <;> simp [foldQ,Nat.add_comm]

def row (c : Role) (r : Nat) (ts : List (Table A)) : Run Row :=
  let a := scan (mode true c) (.bit true true) ts
  let b := scan (mode true c) (.bit true false) ts
  let d := scan (mode false c) (.bit false true) ts
  let e := scan (mode false c) (.bit false false) ts
  let someGap := scan false .gap ts
  let everyGap := scan true .gap ts
  let g := if r=0 then (a.val && !d.val) || (b.val && !e.val) else
    match c with
    | U => a.val && someGap.val
    | E => !e.val && someGap.val
    | C => everyGap.val
  ⟨⟨a.val,b.val,d.val,e.val,g⟩,
    1+a.ticks+b.ticks+d.ticks+e.ticks+someGap.ticks+everyGap.ticks⟩

theorem row_eq (c : Role) (r : Nat) (ts : List (Table A)) :
    row c r ts = ⟨stepRow c r ts,7+6*ts.length⟩ := by
  simp only [row,scan_eq]
  congr 1
  omega

def up : Word → Nat → Tree A → Run (Table A)
  | [], _, t => ⟨.node (t.val,⟨true,false,true,false,false⟩) [],1⟩
  | c::w, r, t =>
    let ts := collect (up w (r-1)) t.kids
    let z := row c r ts.val
    ⟨.node (t.val,z.val) ts.val, 1+ts.ticks+z.ticks⟩

def downPass : Word → Nat → Bits → Table A → Run (Tree (A × Bool))
  | _, 0, p, t => ⟨.node (t.val.1,applyBits p t.val.2.top) [],1⟩
  | [], _+1, p, t => ⟨.node (t.val.1,applyBits p false) [],1⟩
  | c::w, r+1, p, t =>
    let ts := collect (fun s => downPass w r (pass p c s.val.2.gap) s) t.kids
    ⟨.node (t.val.1,false) ts.val,1+ts.ticks⟩

def algorithm (w : Word) (r : Nat) (t : Tree A) : Run (Bool × Tree (A × Bool)) :=
  let z := up w r t
  let y := downPass w r (false,true) z.val
  ⟨(z.val.val.2.gap,y.val),1+z.ticks+y.ticks⟩

theorem up_spec (w : Word) (r : Nat) (t : Tree A) :
    (up w r t).val=build w r t ∧ (up w r t).ticks ≤ 9*(nodes w t+edges w t) := by
  induction w generalizing r t with
  | nil => simp [up,build,nodes,edges]
  | cons c w ih =>
    have v := mapped t.kids (up w (r-1)) (build w (r-1)) (fun x => (ih _ x).1)
    have b := paid t.kids (up w (r-1)) 9 (nodes w) (edges w) (fun x => (ih _ x).2)
    simp only [up,build,v,row_eq,List.length_map,nodes,edges]
    exact ⟨True.intro,by omega⟩

theorem down_spec (w : Word) (r : Nat) (p : Bits) (t : Table A) :
    (downPass w r p t).val=mark w r p t ∧ (downPass w r p t).ticks ≤ 2*(nodes w t+edges w t) := by
  induction w generalizing r p t with
  | nil => cases r <;> simp [downPass,mark,nodes,edges]
  | cons c w ih =>
    cases r with
    | zero => simp [downPass,mark,nodes,edges]; omega
    | succ r =>
      let f := fun s : Table A => downPass w r (pass p c s.val.2.gap) s
      let g := fun s : Table A => mark w r (pass p c s.val.2.gap) s
      have v := mapped t.kids f g (fun x => (ih _ _ x).1)
      have b := paid t.kids f 2 (nodes w) (edges w) (fun x => (ih _ _ x).2)
      simp only [downPass,mark,nodes,edges]
      exact ⟨congrArg (Tree.node (t.val.1,false)) v, by dsimp [f] at b; omega⟩

theorem shape (w : Word) (r : Nat) (t : Tree A) :
    nodes w (build w r t)=nodes w t ∧ edges w (build w r t)=edges w t := by
  induction w generalizing r t with
  | nil => simp [nodes,edges]
  | cons c w ih =>
    have n : nodes w ∘ build (A:=A) w (r-1) = nodes w := funext fun x => (ih _ x).1
    have e : edges w ∘ build (A:=A) w (r-1) = edges w := funext fun x => (ih _ x).2
    simp only [build,nodes,edges,Tree.kids,List.length_map,List.map_map,n,e,and_self]

def inputSize (w : Word) (t : Tree A) := w.length+nodes w t+edges w t

theorem solve_cost (w : Word) (r : Nat) (t : Tree A) :
    (algorithm w r t).val=solve w r t ∧ (algorithm w r t).ticks ≤ 12*inputSize w t := by
  obtain ⟨u,z⟩ := up_spec w r t
  obtain ⟨d,s⟩ := down_spec w r (false,true) (build w r t)
  rw [(shape w r t).1,(shape w r t).2] at s
  have n : 0 < nodes w t := by cases w <;> simp [nodes] <;> omega
  simp only [algorithm,solve,u,d,inputSize]
  exact ⟨True.intro,by omega⟩

/-- A true first bit reports a counterexample. At the cutoff the marked tree
    contains the separating set, represented by prefix nodes. -/
theorem linear_witness {G : Scope A} {w : Word} {t : Tree A} (r : Nat)
    (h : Covers G w t) (hr : r ≤ w.length) :
    let z := algorithm w r t
    z.ticks ≤ 12*inputSize w t ∧
    (z.val.1=true ↔ Can G w r) ∧
    (∀ xs, xs.length=r → (Reads z.val.2 xs true ↔ Legal G xs ∧ (W w r).holds G xs)) ∧
    (z.val.1=true → Gap G w ((W w r).holds G)) := by
  obtain ⟨v,s⟩ := solve_cost w r t
  obtain ⟨b,j,k,_⟩ := prefix_algorithm r h hr
  dsimp only
  rw [v]
  exact ⟨s,b,j,k⟩

theorem prefixLegal (r : Nat) {G : Scope A} {xs : List A} (h : Legal G xs) :
    Legal G (xs.take r) := by
  induction r generalizing G xs with
  | zero => simp [Legal]
  | succ r ih =>
    cases xs with
    | nil => exact h
    | cons x xs => exact ⟨h.1,ih h.2⟩

/-- Read a counterexample directly from the returned tree, independent of W. -/
theorem returned {G : Scope A} {w : Word} {t : Tree A} (r : Nat)
    (h : Covers G w t) (hr : r ≤ w.length) :
    let z := algorithm w r t
    z.ticks ≤ 12*inputSize w t ∧ (z.val.1=true ↔ Can G w r) ∧
    (z.val.1=true ↔ Gap G w (fun xs => Reads z.val.2 (xs.take r) true)) := by
  obtain ⟨s,b,j,k⟩ := linear_witness r h hr
  refine ⟨s,b,fun p => ?_,fun g => b.mpr ⟨fun ys => Reads (algorithm w r t).val.2 ys true,g⟩⟩
  have f (v : Bool) : run G w v (fun xs => Reads (algorithm w r t).val.2 (xs.take r) true)
      ↔ run G w v ((W w r).holds G) := by
    apply run_congr
    intro xs m a
    rw [j _ (by simp [m,hr]),and_iff_right (prefixLegal r a)]
    exact (W w r).take G xs r (width_bound w r)
  exact ⟨(f true).mpr (k p).1,mt (f false).mp (k p).2⟩
end QP.Cost
