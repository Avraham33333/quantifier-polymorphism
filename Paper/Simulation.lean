import Paper.Turing
namespace Physical
open ClassicalTM
open BitModel
open Op
set_option autoImplicit false

/-- Only the current cell and those to its right represent the stack.
Discarded cells to the left may hold any old symbols. -/
def Fits (s : S) (t : ClassicalTM.Tape Sym) : Prop :=
  ∀ j : Nat, t.atCell (t.pos+j) = s[j]?.join
theorem Fits.top {s t} (h : Fits s t) : t.head=look s := by
  have := h 0
  cases s <;>simpa [ClassicalTM.Tape.head,look] using this
def motion : Op → Move
  | hold => .stay
  | pop => .right
  | push _ => .left
def pending : Op → Option Sym
  | push x => some x
  | _ => none
def travel (t : ClassicalTM.Tape Sym) (o : Op) := t.write t.head (motion o)
def finish (t : ClassicalTM.Tape Sym) (v : Option Sym) := t.write (v.getD t.head) .stay

theorem travel_eq (t : ClassicalTM.Tape Sym) (o : Op) :
    travel t o = ⟨t.pos+(motion o).toInt,t.atCell⟩ := by
  unfold travel ClassicalTM.Tape.write ClassicalTM.Tape.head
  congr 1; funext i;split <;> simp_all

theorem finish_pos (t : ClassicalTM.Tape Sym) (v) : (finish t v).pos=t.pos := by simp [finish,ClassicalTM.Tape.write,Move.toInt]

theorem Fits.advance {s t} (h : Fits s t) (o : Op) :
    Fits (applyOp o s) (finish (travel t o) (pending o)) := by
  rw [travel_eq]
  intro j
  rw [finish_pos]
  cases o with
  | hold =>
    simp only [finish,ClassicalTM.Tape.write,motion,Move.toInt,Int.add_zero,pending,
      Option.getD_none,ClassicalTM.Tape.head,applyOp]
    split
    · rename_i e; rw [←e]; exact h j
    · exact h j
  | pop =>
    have a := h (j+1)
    have e : s.tail[j]?=s[j+1]? := by cases s <;> simp
    change (if t.pos+1+(j : Int)=t.pos+1 then t.atCell (t.pos+1) else t.atCell (t.pos+1+j))=s.tail[j]?.join
    rw [e,←a];split <;>congr 1 <;>omega
  | push x =>
    cases j with
    | zero => simp [finish,ClassicalTM.Tape.write,motion,Move.toInt,pending,applyOp]
    | succ n =>
      change (if t.pos + -1 + ((n+1 : Nat) : Int)=t.pos + -1 then x else
        t.atCell (t.pos + -1 + ((n+1 : Nat) : Int))) = s[n]?.join
      rw [←h n];split
      · omega
      · congr 1;omega
abbrev Port := Option Bool
def select {α} (s : Bank α) : Port → α
  | none => s.a
  | some false => s.b
  | some true => s.c
def read3 (f : Port → Sym) : View := ⟨f none,f (some false),f (some true)⟩
abbrev Disks := Port → ClassicalTM.Tape Sym
def Holds (s : Mem) (d : Disks) : Prop := ∀ i, Fits (select s i) (d i)
theorem Holds.read {s d} (h : Holds s d) :
    read3 (fun i => (d i).head)=see s := by
  exact congrArg (fun f => read3 f) (show (fun i => (d i).head)=(fun i => look (select s i))
    from funext (fun i => (h i).top))

abbrev Latch := Port → Option Sym
abbrev PC (m : Control) := Option m.Q ⊕ (Option m.Q × Latch)
def dispatch (m : Control) (q : PC m) (a : Port → Sym) :
    PC m × (Port → Sym) × (Port → Move) :=
  match q with
  | .inl none => (.inl none,a,fun _ => .stay)
  | .inl (some p) =>
    let w := m.delta p (read3 a)
    (.inr (w.1,fun i => pending (select w.2 i)),a,fun i => motion (select w.2 i))
  | .inr (k,b) => (.inl k,fun i => (b i).getD (a i),fun _ => .stay)
def hardware (m : Control) : Machine where
  Q := PC m
  I := Port
  Γ := Sym
  states := inferInstance
  tapes := inferInstance
  alphabet := inferInstance
  main := none
  aux := some false
  distinct := by decide
  symbols := id
  unique := fun _ _ e => e
  beginQ := .inl (some m.entry)
  halt := fun q => match q with | .inl none => true | _ => false
  accepts := fun _ a => (a none).getD false
  transition := dispatch m

def place (m : Control) (q : Option m.Q) (d : Disks) : (hardware m).Config := (Sum.inl q,d)
def moved (d : Disks) (w : Bank Op) : Disks :=
  fun i => finish (travel (d i) (select w i)) (pending (select w i))
theorem Holds.move {d s} (h : Holds s d) (w : Bank Op) : Holds (act w s) (moved d w) := by
  rintro (_|(_|_)) <;> exact Fits.advance (h _) _
theorem two_steps (m : Control) (q : m.Q) (s : Mem) (d : Disks) (h : Holds s d)
    (r : Option m.Q) (w : Bank Op) (e : m.delta q (see s)=(r,w)) :
    (hardware m).run (place m (some q) d) 2 = place m r (moved d w) := by
  have first : (hardware m).step (place m (some q) d) =
      (Sum.inr (r,fun i => pending (select w i)),fun i => travel (d i) (select w i)) := by
    let start := fun f : Option m.Q × Bank Op =>
      ((Sum.inr (f.1,fun i => pending (select f.2 i)) : PC m),fun i => travel (d i) (select f.2 i))
    change start (m.delta q (read3 (fun i => (d i).head))) = start (r,w)
    rw [h.read,e]
  rw [show (hardware m).run (place m (some q) d) 2 =
    (hardware m).step ((hardware m).step (place m (some q) d)) from rfl,first]
  rfl

theorem Walk.sim {m : Control} {q s t k} (h : Walk m q s t k)
    (d : Disks) (h1 : Holds s d) :
    ∃ u : Disks, Holds t u ∧
      (hardware m).run (place m q d) (2*k) = place m none u := by
  induction h generalizing d with
  | done => exact ⟨d,h1,(hardware m).absorbing _ rfl _⟩
  | @step q s t n u w e _ ih =>
    obtain ⟨v,hv,j⟩ := ih _ (h1.move w)
    refine ⟨v,hv,?_⟩
    rw [Nat.mul_add,Nat.mul_one,Machine.run_add,two_steps m q s d h1 _ _ e,j]
  | @slack q s t n k _ e ih =>
    obtain ⟨v,hv,j⟩ := ih d h1
    refine ⟨v,hv,?_⟩
    rw [show 2*k=2*n+(2*k-2*n) by omega,Machine.run_add,j]
    exact (hardware m).absorbing _ rfl _
end Physical
namespace Physical
open ClassicalTM BitModel Code Op
set_option autoImplicit false
theorem word_nth (x : Bits) (n : Nat) : (word x [])[n]?.join = x[n]? := by
  induction x generalizing n with
  | nil => cases n <;>simp
  | cons b x ih => cases n <;>simp [ih]
def startMem (x y : Bits) : Mem := ⟨word x [], word y [], []⟩
theorem initial_ok (m : Control) (x y : Bits) :
    Holds (startMem x y) ((hardware m).initial x y).2 := by
  rintro (_|(_|_)) j <;>
    simp [startMem,select,Machine.initial,Machine.inputAt,hardware,Machine.value,word_nth]

theorem launch (p : Code) (x y z : Bits) (s t : S) (n : Nat)
    (exec : Exec p (startMem x y) ⟨word z [],s,t⟩ n) :
    let M := hardware (control p)
    let c := M.run (M.initial x y) (2*n)
    M.output c z ∧ (M.yes c ↔ z.headD false=true) := by
  obtain ⟨d,h,e⟩ := (finite_control exec).sim _ (initial_ok _ x y)
  change (hardware (control p)).run ((hardware (control p)).initial x y) _ =
    place _ _ _ at e
  dsimp only
  rw [e]
  have a : Fits (word z []) (d none) := h none
  refine ⟨⟨rfl,fun i _ => ?_⟩,?_⟩
  · exact (a i).trans (word_nth z i)
  · change (true=true ∧ (d none).head.getD false=true) ↔ _
    rw [a.top];cases z <;>simp [look,List.headD]

theorem compute {f : Bits → Bits} (h : BitModel.Fast f) : ClassicalTM.Computes f := by
  have q : Poly (fun x : Bits => x) f :=
    ((Poly.input.fromBits.thenP h.1).toBits (v:=f))
  obtain ⟨p,k,b,r⟩ := q
  exact ⟨hardware (control p),_,.mul (.num 2) b,fun x =>
    (launch p x [] (f x) (word [] []) [] _ (r x [] _ [])).1⟩

theorem decide {L : Lang} (h : BitModel.Decides L) : ClassicalTM.P L := by
  obtain ⟨f,u,e⟩ := h
  have q : Poly (fun x : Bits => x) (fun x => [f x]) := Poly.input.fromBits.thenP u.1
  obtain ⟨p,k,b,r⟩ := q
  refine ⟨hardware (control p),_,.mul (.num 2) b,fun x => ?_⟩
  have a := launch p x [] [f x] (word [] []) [] _ (r x [] _ [])
  exact ⟨a.1.1,(e x).symm.trans a.2.symm⟩

def prependPair (p : Code) :=
  seq p (seq (literal hold hold (push none)) (seq ac (seq ba (seq ca (literal hold hold pop)))))
theorem pair_ok {p x n} (h : Run p x (quoteBits x) n) (y : Bits) :
    Exec (prependPair p) (startMem x y) ⟨word (frame x y.reverse) [],[none],[]⟩
      (n+4*(1+2*x.length)+2*y.length+5) := by
  have u := ac_ok (quoteBits x) [] (word y []) [none]
  rw [←word_rev] at u
  have v := ba_ok y [none] [] (word (quoteBits x).reverse [])
  rw [←word_rev] at v
  refine .weaken (.chain (h _ _ _) (.chain .instr (.chain u (.chain v
    (.chain (returnC (quoteBits x) y.reverse _ _ _) .instr))))) ?_
  rw [qlen];omega

/-- An actual deterministic two-input verifier with the length of the
second input bounded by an arbitrary polynomial. -/
theorem verifier {f : Bits × Bits → Bool} (hf : BitModel.Fast f)
    {q : Nat → Nat} (bq : Bound q) :
    ∃ (M : Machine) (p : Nat → Nat), Bound p ∧
      ∀ x y : Bits, y.length≤q x.length →
      let c := M.run (M.initial x y) (p x.length)
      M.halt c.1=true ∧ (M.yes c ↔ f (x,y)=true) := by
  have H : Poly (fun z : Bits × Bits => frame z.1 z.2.reverse)
      (fun z => frame z.1 z.2.reverse) := .input
  have R : Poly (fun z : Bits × Bits => frame z.1 z.2.reverse) (fun z => z.2) :=
    H.rest.rev.replace (by simp)
  have D : Poly (fun z : Bits × Bits => frame z.1 z.2.reverse) (fun z => [f z]) :=
    (H.first.fromBits.pair R.fromBits).thenP hf.1
  obtain ⟨p,k,b,r⟩ := D
  have Q : Poly (fun x : Bits => x) quoteBits := Poly.input.quote
  obtain ⟨g,t,d,s⟩ := Q
  have L : Bound (fun n => 1+2*n) := .add (.num 1) (.mul (.num 2) .var)
  have B : Bound (fun n => t n+4*(1+2*n)+2*q n+5) :=
    .add (.add (.add d (.mul (.num 4) L)) (.mul (.num 2) bq)) (.num 5)
  let full := seq (prependPair g) p
  refine ⟨hardware (control full),_,.mul (.num 2) (.add B (b.sub (.add L bq))),?_⟩
  intro x y e
  have f1 := pair_ok (s x) y
  have z := launch full x y [f (x,y)] [none] [] _ (.chain f1 (r (x,y) [] [none] []))
  simp only [List.length_reverse,frame_len] at z
  let T := fun i => 2*((t x.length+4*(1+2*x.length)+2*i+5)+k (1+2*x.length+i))
  let M := hardware (control full)
  let init := M.initial x y
  change M.halt (M.run init (T (q x.length))).1=true ∧
    (M.yes (M.run init (T (q x.length))) ↔ f (x,y)=true)
  have r1 : T y.length ≤ T (q x.length) := by
    have := b.mono (Nat.add_le_add_left e (1+2*x.length))
    unfold T;omega
  have stay : M.run init (T (q x.length)) = M.run init (T y.length) := by
    rw [show T (q x.length)=T y.length+(T (q x.length)-T y.length) by omega,Machine.run_add]
    exact M.absorbing _ z.1.1 _
  rw [stay];exact ⟨z.1.1,z.2⟩
end Physical
