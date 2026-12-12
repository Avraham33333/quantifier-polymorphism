import Paper.PrefixTime

/-! Word widths on the packed representation. Identifiers are opaque input
words. All generated pointers and counters stay within a linear range,
including during intermediate instructions, before the halt. -/
namespace QP.RAM
set_option autoImplicit false
variable {A : Type}

def small (b : Nat) : Scalar A → Prop
  | .num n => n ≤ b
  | _ => True

def sized (b : Nat) : Val A → Prop
  | .data x => small b x
  | .pair x y => sized b x ∧ sized b y

def fits (b : Nat) : Slot A → Prop
  | .ptr i => i ≤ b
  | .data x => small b x

def bounded (b : Nat) (h : Heap A) := ∀ i, fits b (h.read i)
def operands (b : Nat) : List (Slot A) → Prop
  | [] => True
  | x::xs => fits b x ∧ operands b xs
def Fits (b : Nat) (s : State A) :=
  bounded b s.mem ∧ fits b s.root ∧ operands b s.temp

variable {b : Nat} {h : Heap A} {x : Slot A}

theorem store_fits (m : bounded b h) (p : fits b x) : bounded b (store h x) := by
  intro i
  simp only [store]
  split
  · exact p
  · exact m i

theorem load_fits (m : bounded b h) (d : Bool) (y : Slot A) : fits b (load h d y) := by
  cases y with
  | data => exact True.intro
  | ptr => exact m _

theorem pred_fits (p : fits b x) : fits b x.pred := by
  rcases x with (s|i)
  · cases s <;> simp only [fits,Slot.pred,Scalar.pred,small] at p ⊢ <;> first | trivial | omega
  · exact True.intro

theorem preserve (rom : ROM) (s : State A) (a : Fits b s) (hn : s.mem.next ≤ b) :
    Fits b (tick rom s) := by
  rcases s with ⟨is,h,x,st⟩
  obtain ⟨m,p,l⟩ := a
  change bounded b h at m
  change fits b x at p
  change operands b st at l
  change h.next ≤ b at hn
  cases is with
  | nil => exact ⟨m,p,l⟩
  | cons i is =>
    cases i with
    | root => exact ⟨m,p,p,l⟩
    | lit => exact ⟨m,p,True.intro,l⟩
    | read d =>
      cases st with
      | nil => exact ⟨m,p,l⟩
      | cons y ys => exact ⟨m,p,load_fits m d y,l.2⟩
    | pred =>
      cases st with
      | nil => exact ⟨m,p,l⟩
      | cons y ys => exact ⟨m,p,pred_fits l.1,l.2⟩
    | alu =>
      rcases st with _|⟨y,_|⟨z,ys⟩⟩
      · exact ⟨m,p,l⟩
      · exact ⟨m,p,l⟩
      · exact ⟨m,p,True.intro,l.2.2⟩
    | first =>
      cases st with
      | nil => exact ⟨m,p,l⟩
      | cons y ys => exact ⟨store_fits m l.1,p,l.2⟩
    | second =>
      cases st with
      | nil => exact ⟨m,p,l⟩
      | cons y ys => exact ⟨store_fits m l.1,p,Nat.le_trans (Nat.sub_le _ _) hn,l.2⟩
    | jump =>
      rcases st with _|⟨y,_|⟨z,ys⟩⟩
      · exact ⟨m,p,l⟩
      · exact ⟨m,l.1,True.intro⟩
      · exact ⟨m,p,l⟩
    | branch =>
      rcases st with _|⟨y,_|⟨z,ys⟩⟩
      · exact ⟨m,p,l⟩
      · exact ⟨m,p,True.intro⟩
      · exact ⟨m,p,l⟩

theorem layout_fits (v : Val A) (sv : sized b v) (m : bounded b h)
    (n : (layout h v).1.next ≤ b) :
    bounded b (layout h v).1 ∧ fits b (layout h v).2 := by
  induction v generalizing h with
  | data s => exact ⟨m,sv⟩
  | pair x y ix iy =>
    have f := (layout_ok y (layout h x).1).1.1
    rw [layout] at n ⊢
    simp only [store] at n
    obtain ⟨u,v⟩ := ix sv.1 m (by omega)
    obtain ⟨w,z⟩ := iy sv.2 u (by omega)
    exact ⟨store_fits (store_fits w v) z,by dsimp only [fits]; omega⟩

theorem sized_list {B : Type} (f : B → Val A) (ts : List B)
    (p : ∀ t ∈ ts, sized b (f t)) : sized b (pack (ts.map f)) := by
  induction ts with
  | nil => exact True.intro
  | cons t ts ih => exact ⟨p t (by simp),ih (fun x h => p x (List.mem_cons_of_mem _ h))⟩

theorem sized_input (w : Word) (r : Nat) (t : Tree A) (ht : Proper w t) (hr : r ≤ b) :
    sized b (input w r t) := by
  refine ⟨⟨sized_list _ _ (fun _ _ => True.intro),hr⟩,?_⟩
  induction w generalizing t with
  | nil =>
    rcases t with ⟨a,ts⟩
    change ts = [] at ht
    rw [raw_node,ht]
    exact ⟨True.intro,True.intro⟩
  | cons c w ih =>
    rcases t with ⟨a,ts⟩
    rw [Proper] at ht
    rw [raw_node]
    exact ⟨True.intro,sized_list _ _ (fun u h => ih _ (ht.2 u h))⟩

theorem width (w : Word) (r : Nat) (t : Tree A) (ht : Proper w t) (hr : r ≤ w.length)
    (i : Nat) (hi : i ≤ 3960 * Cost.inputSize w t) :
    let N := Cost.inputSize w t
    let x := loadInput w r t
    let s := execute x.1 x.2 i
    Fits (3962*N+4) s ∧ s.mem.next ≤ 3962*N+4 ∧ s.temp.length ≤ 55 := by
  let d := 3962 * Cost.inputSize w t + 4
  let z := loadInput w r t
  have size : z.1.next = 2*Cost.inputSize w t+4 := (input_size w r t ht).2
  have h : r ≤ d := by unfold d Cost.inputSize; omega
  have m : bounded d z.1 ∧ fits d z.2 :=
    layout_fits (input w r t) (sized_input _ _ _ ht h) (h:=blank)
      (fun _ => True.intro) (by change z.1.next ≤ d; unfold d; omega)
  have bd (j : Nat) (hj : j ≤ 3960 * Cost.inputSize w t) :
      (execute z.1 z.2 j).mem.next ≤ d := by
    have := (resources z.1 z.2 j).2
    unfold d
    omega
  refine ⟨?_,bd i hi,(resources z.1 z.2 i).1⟩
  induction i with
  | zero => exact ⟨m.1,m.2,True.intro⟩
  | succ i ih =>
    have j := Nat.le_trans (Nat.le_succ _) hi
    change Fits d (run _ (i+1) (start program .boot z.1 z.2))
    rw [run_add]
    exact preserve _ _ (ih j) (bd i j)

-- On this canonical layout the only hypotheses are the tree and cutoff
-- conditions of Proposition 10. Every state through the halt is covered.
theorem packed (w : Word) (r : Nat) (t : Tree A) (ht : Proper w t) (hr : r ≤ w.length) :
    let N := w.length + nodes w t + edges w t
    let x := loadInput w r t
    x.1.next = 2*N+4 ∧
    ∃ j ≤ 3960*N,
      (∀ i ≤ j, let u := execute x.1 x.2 i
                Fits (3962*N+4) u ∧ u.mem.next ≤ 3962*N+4 ∧ u.temp.length ≤ 55) ∧
      let s := execute x.1 x.2 j
      s.code = [] ∧ s.temp = [] ∧
      ∃ (fail : Bool) (marks : Tree (A × Bool)),
        Rep s.mem s.root (output (fail,marks)) ∧
        load s.mem false s.root = .data (.tag (.bit fail)) ∧
        (fail=false ↔ ∀ f : List A → Prop,
          QP.run (treeScope t) w true (fun xs => f (xs.take r)) →
          QP.run (treeScope t) w false (fun xs => f (xs.take r))) ∧
        (fail=true ↔ Gap (treeScope t) w (fun xs => Reads marks (xs.take r) true)) := by
  obtain ⟨rep,sz⟩ := input_size w r t ht
  obtain ⟨j,jb,out⟩ := proposition10 w r t ht hr rep
  exact ⟨sz,j,jb,fun i hi => width w r t ht hr i (Nat.le_trans hi jb),out⟩

end QP.RAM
