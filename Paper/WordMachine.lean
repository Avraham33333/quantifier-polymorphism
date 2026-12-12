import Paper.Cost

/-! A deterministic word machine. The heap stores single words. It is addressed
by natural numbers and grows at its right end. The only operations on an
identifier are loading, copying and storing. Natural counters support the
zero test and saturating predecessor. The ALU takes only finite tags.
A pair occupies two consecutive addresses. A pointer is its first address.
Code is read-only. The operand stack is empty at every block boundary. -/
namespace QP.RAM
set_option autoImplicit false
variable {A : Type}

-- Six Boolean reductions, accumulated in one finite state.
structure Sums where
  tt : Bool
  tf : Bool
  ft : Bool
  ff : Bool
  someGap : Bool
  everyGap : Bool

def seed (c : Role) : Sums :=
  ⟨mode true c, mode true c, mode false c, mode false c, false, true⟩

def combine (u b d : Bool) := if u then b && d else b || d

def extend (c : Role) (x : Row) (s : Sums) : Sums :=
  ⟨combine (mode true c) x.tt s.tt, combine (mode true c) x.tf s.tf,
   combine (mode false c) x.ft s.ft, combine (mode false c) x.ff s.ff,
   x.gap || s.someGap, x.gap && s.everyGap⟩

def finish (c : Role) (atCut : Bool) (s : Sums) : Row :=
  ⟨s.tt,s.tf,s.ft,s.ff,if atCut then (s.tt && !s.ft) || (s.tf && !s.ff) else
    match c with
    | .U => s.tt && s.someGap
    | .E => !s.ff && s.someGap
    | .C => s.everyGap⟩

inductive Tag where
  | nil
  | bit (b : Bool)
  | role (c : Role)
  | row (x : Row)
  | acc (c : Role) (s : Sums)
  | fn (p : Bits)
  | pending (p : Bits) (c : Role)

inductive Gate where
  | seed | extend | finish | prepare | pass | mark | gap

-- A fixed two-input table. No table entry can inspect an address or a label.
def gate : Gate → Tag → Tag → Tag
  | .seed, .role c, _ => .acc c (seed c)
  | .extend, .row x, .acc c s => .acc c (extend c x s)
  | .finish, .bit b, .acc c s => .row (finish c b s)
  | .prepare, .fn p, .role c => .pending p c
  | .pass, .pending p c, .row x => .fn (pass p c x.gap)
  | .mark, .fn p, .row x => .bit (applyBits p x.top)
  | .gap, .row x, _ => .bit x.gap
  | _, _, _ => .nil

inductive Scalar (A : Type) where
  | label (a : A)
  | num (n : Nat)
  | tag (t : Tag)

def Scalar.view : Scalar A → Tag
  | .tag t => t
  | .num n => .bit (n == 0)
  | .label _ => .bit false

def Scalar.pred : Scalar A → Scalar A
  | .num n => .num (n-1)
  | _ => .tag .nil

def emptyTag : Tag → Bool
  | .nil | .bit true => true
  | _ => false

inductive Slot (A : Type) where
  | data (s : Scalar A)
  | ptr (i : Nat)

def Slot.view : Slot A → Tag
  | .data s => s.view
  | .ptr _ => .bit false

def Slot.pred : Slot A → Slot A
  | .data s => .data s.pred
  | .ptr _ => .data (.tag .nil)

structure Heap (A : Type) where
  next : Nat
  read : Nat → Slot A

def blank : Heap A := ⟨0,fun _ => .data (.tag .nil)⟩

def store (m : Heap A) (x : Slot A) : Heap A :=
  ⟨m.next+1, fun i => if i=m.next then x else m.read i⟩

def load (m : Heap A) (right : Bool) : Slot A → Slot A
  | .ptr i => m.read (if right then i+1 else i)
  | .data _ => .data (.tag .nil)

inductive Phase where | up | down
inductive PC where
  | boot
  | visit (p : Phase) | leaf (p : Phase) | enter (p : Phase)
  | kids (p : Phase) | empty (p : Phase) | child (p : Phase)
  | back (p : Phase) | resume (p : Phase) | done (p : Phase)
  | give (p : Phase) | node (p : Phase) | cons (p : Phase)
  | halt

inductive Instr where
  | root | lit (t : Tag) | read (right : Bool) | pred
  | first | second | alu (g : Gate)
  | jump (q : PC) | branch (yes no : PC)

structure State (A : Type) where
  code : List Instr
  mem : Heap A
  root : Slot A
  temp : List (Slot A)

abbrev ROM := PC → List Instr

-- An instruction can access at most one heap word. The two stores for a
-- pair are consecutive. The second replaces its operand by the base address.
def tick (rom : ROM) : State A → State A
  | ⟨.root::is,m,x,st⟩ => ⟨is,m,x,x::st⟩
  | ⟨.lit t::is,m,x,st⟩ => ⟨is,m,x,.data (.tag t)::st⟩
  | ⟨.read b::is,m,x,y::st⟩ => ⟨is,m,x,load m b y::st⟩
  | ⟨.pred::is,m,x,y::st⟩ => ⟨is,m,x,y.pred::st⟩
  | ⟨.alu g::is,m,x,y::z::st⟩ => ⟨is,m,x,.data (.tag (gate g y.view z.view))::st⟩
  | ⟨.first::is,m,x,y::st⟩ => ⟨is,store m y,x,st⟩
  | ⟨.second::is,m,x,y::st⟩ => ⟨is,store m y,x,.ptr (m.next-1)::st⟩
  | ⟨.jump q::_,m,_,[y]⟩ => ⟨rom q,m,y,[]⟩
  | ⟨.branch u v::_,m,x,[y]⟩ => ⟨rom (if emptyTag y.view then u else v),m,x,[]⟩
  | s => s

def run {B : Type} (f : B → B) : Nat → B → B
  | 0, x => x
  | k+1, x => run f k (f x)

variable {B : Type} {f : B → B} {n m : Nat} {x y z : B}

theorem run_add (f : B → B) (n m : Nat) (x : B) :
    run f (n+m) x = run f m (run f n x) := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih => rw [Nat.succ_add,run,run,ih]

def Within (f : B → B) (n : Nat) (x y : B) := ∃ k ≤ n, run f k x = y

theorem one (h : f x = y) : Within f 1 x y := ⟨1,Nat.le_refl _,h⟩

theorem chain (h : Within f n x y) (g : Within f m y z) :
    Within f (n+m) x z := by
  obtain ⟨i,hi,e⟩ := h
  obtain ⟨j,hj,d⟩ := g
  exact ⟨i+j,Nat.add_le_add hi hj,by rw [run_add,e,d]⟩

theorem widen (h : Within f n x y) (e : n ≤ m) : Within f m x y := by
  obtain ⟨k,l,s⟩ := h
  exact ⟨k,Nat.le_trans l e,s⟩

-- Symbolic pairs are used only for the simulation proof.
inductive Val (A : Type) where
  | data (s : Scalar A)
  | pair (l r : Val A)

def Val.view : Val A → Tag
  | .data s => s.view
  | .pair _ _ => .bit false

def Val.pred : Val A → Val A
  | .data s => .data s.pred
  | .pair _ _ => .data (.tag .nil)

def Val.field (b : Bool) : Val A → Val A
  | .pair l r => if b then r else l
  | .data _ => .data (.tag .nil)

def atom (t : Tag) : Val A := .data (.tag t)

inductive Rep (h : Heap A) : Slot A → Val A → Prop where
  | data (s) : Rep h (.data s) (.data s)
  | pair {i u v} : i+1 < h.next → Rep h (h.read i) u → Rep h (h.read (i+1)) v →
      Rep h (.ptr i) (.pair u v)

def Ext (h k : Heap A) := h.next ≤ k.next ∧ ∀ i, i < h.next → k.read i = h.read i

variable {h k j : Heap A} {a b : Slot A} {u v : Val A}

theorem same (h : Heap A) : Ext h h := ⟨Nat.le_refl _,fun _ _ => rfl⟩
theorem later (p : Ext h k) (q : Ext k j) : Ext h j :=
  ⟨Nat.le_trans p.1 q.1,fun i hi => (q.2 i (Nat.lt_of_lt_of_le hi p.1)).trans (p.2 i hi)⟩

theorem fresh (h : Heap A) (a : Slot A) : Ext h (store h a) :=
  ⟨Nat.le_succ _,fun _ hi => ite_eq_right (Nat.ne_of_lt hi)⟩

theorem keep (p : Ext h k) (r : Rep h a u) : Rep k a u := by
  induction r with
  | data s => exact .data s
  | @pair i u v hi _ _ l r =>
    exact .pair (Nat.lt_of_lt_of_le hi p.1)
      (by rw [p.2 i (by omega)]; exact l) (by rw [p.2 (i+1) hi]; exact r)

theorem allocate (ra : Rep h a u) (rb : Rep h b v) :
    Rep (store (store h a) b) (.ptr h.next) (.pair u v) := by
  have e := later (fresh h a) (fresh (store h a) b)
  exact .pair (Nat.lt_succ_self _) (by simpa [store] using keep e ra)
    (by simpa [store] using keep e rb)

theorem read_ok (p : Rep h a u) (d : Bool) :
    Rep h (load h d a) (u.field d) := by
  cases p with
  | data s => exact .data _
  | pair _ l r => cases d; exact l; exact r

theorem view_ok (p : Rep h a u) : a.view = u.view := by cases p <;> rfl
theorem pred_ok (p : Rep h a u) : Rep h a.pred u.pred := by cases p <;> exact .data _

-- The source language is first order. Its constructors are the complete
-- instruction selection rules. In particular, there is no host function call.
inductive Expr where
  | root | lit (t : Tag) | field (d : Bool) (e : Expr) | pred (e : Expr)
  | pair (l r : Expr) | alu (g : Gate) (l r : Expr)

def eval (w : Val A) : Expr → Val A
  | .root => w
  | .lit t => atom t
  | .field b e => (eval w e).field b
  | .pred e => (eval w e).pred
  | .pair l r => .pair (eval w l) (eval w r)
  | .alu g l r => atom (gate g (eval w l).view (eval w r).view)

def emit : Expr → List Instr
  | .root => [.root]
  | .lit t => [.lit t]
  | .field b e => emit e ++ [.read b]
  | .pred e => emit e ++ [.pred]
  | .pair l r => emit r ++ emit l ++ [.first,.second]
  | .alu g l r => emit r ++ emit l ++ [.alu g]

theorem emit_ok (e : Expr) (rom : ROM) (p : Rep h a u) (is : List Instr) (st : List (Slot A)) :
    ∃ k b, Ext h k ∧ Rep k b (eval u e) ∧
      run (tick rom) (emit e).length ⟨emit e ++ is,h,a,st⟩ = ⟨is,k,a,b::st⟩ := by
  induction e generalizing h is st with
  | root => exact ⟨h,a,same h,p,rfl⟩
  | lit t => exact ⟨h,_,same h,.data _,rfl⟩
  | field d e ih =>
    obtain ⟨k,b,hk,pb,r⟩ := ih p (.read d::is) st
    refine ⟨k,_,hk,read_ok pb d,?_⟩
    rw [emit,List.length_append,List.append_assoc,List.cons_append,List.nil_append,run_add,r]; rfl
  | pred e ih =>
    obtain ⟨k,b,hk,pb,r⟩ := ih p (.pred::is) st
    refine ⟨k,_,hk,pred_ok pb,?_⟩
    rw [emit,List.length_append,List.append_assoc,List.cons_append,List.nil_append,run_add,r]; rfl
  | pair l r il ir =>
    obtain ⟨k,b,hk,pb,s⟩ := ir p (emit l ++ .first::.second::is) st
    obtain ⟨j,c,kj,pc,t⟩ := il (keep hk p) (.first::.second::is) (b::st)
    refine ⟨_,_,later (later hk kj) (later (fresh j c) (fresh _ b)),allocate pc (keep kj pb),?_⟩
    simp only [emit,List.length_append,List.append_assoc,List.cons_append,List.nil_append,run_add]
    rw [s,t]; rfl
  | alu g l r il ir =>
    obtain ⟨k,b,hk,pb,s⟩ := ir p (emit l ++ .alu g::is) st
    obtain ⟨j,c,kj,pc,t⟩ := il (keep hk p) (.alu g::is) (b::st)
    refine ⟨j,.data (.tag (gate g c.view b.view)),later hk kj,?_,?_⟩
    · rw [view_ok pb,view_ok pc]; exact .data _
    simp only [emit,List.length_append,List.append_assoc,List.cons_append,List.nil_append,run_add]
    rw [s,t]; rfl

inductive Block where
  | stop
  | go (pc : PC) (e : Expr)
  | branch (e : Expr) (yes no : PC)

abbrev Program := PC → Block

def assemble : Block → List Instr
  | .stop => []
  | .go q e => emit e ++ [.jump q]
  | .branch e y n => emit e ++ [.branch y n]

def code (P : Program) : ROM := fun q => assemble (P q)

def step (P : Program) (s : PC × Val A) : PC × Val A :=
  match P s.1 with
  | .stop => s
  | .go q e => (q,eval s.2 e)
  | .branch e y n => (if emptyTag (eval s.2 e).view then y else n,s.2)

def start (P : Program) (q : PC) (h : Heap A) (a : Slot A) : State A :=
  ⟨code P q,h,a,[]⟩

theorem block_ok (P : Program) (q : PC) (p : Rep h a u) :
    ∃ k b, Rep k b (step P (q,u)).2 ∧
      run (tick (code P)) (code P q).length (start P q h a) =
        start P (step P (q,u)).1 k b := by
  cases e : P q with
  | stop =>
    refine ⟨h,a,by simpa [step,e] using p,?_⟩
    simp [start,code,e,assemble,run,step]
  | go d t =>
    obtain ⟨k,b,_,s,r⟩ := emit_ok t (code P) p [.jump d] []
    refine ⟨k,b,by simpa [step,e] using s,?_⟩
    have z : code P q = emit t ++ [.jump d] := by rw [code,e,assemble]
    simp only [step,e,start,z,List.length_append,run_add,r]
    rfl
  | branch t d f =>
    obtain ⟨k,b,hk,s,r⟩ := emit_ok t (code P) p [.branch d f] []
    refine ⟨k,a,by simpa [step,e] using keep hk p,?_⟩
    have z : code P q = emit t ++ [.branch d f] := by rw [code,e,assemble]
    simp only [step,e,start,z,List.length_append,run_add,r]
    rw [← view_ok s]; rfl

theorem simulate {P : Program} {K : Nat} (bd : ∀ q, (code P q).length ≤ K)
    {s t : PC × Val A} (path : Within (step P) n s t) (p : Rep h a s.2) :
    ∃ k b, Rep k b t.2 ∧
      Within (tick (code P)) (K*n) (start P s.1 h a) (start P t.1 k b) := by
  obtain ⟨i,hi,rfl⟩ := path
  suffices ∃ k b, Rep k b (run (step P) i s).2 ∧
      Within (tick (code P)) (K*i) (start P s.1 h a)
        (start P (run (step P) i s).1 k b) by
    obtain ⟨k,b,r,g⟩ := this
    exact ⟨k,b,r,widen g (Nat.mul_le_mul_left _ hi)⟩
  clear hi
  induction i generalizing h a s with
  | zero => exact ⟨h,a,p,0,Nat.zero_le _,rfl⟩
  | succ i ih =>
    obtain ⟨k,b,r,g⟩ := block_ok P s.1 p
    obtain ⟨j,c,v,z⟩ := ih (s:=step P s) r
    exact ⟨j,c,v,widen (chain (n:=K) ⟨_,bd s.1,g⟩ z) (by rw [Nat.mul_succ,Nat.add_comm]; exact Nat.le_refl _)⟩

-- An allocated pair costs two words. This size counts no sharing.
def words : Val A → Nat
  | .data _ => 0
  | .pair x y => words x + words y + 2

-- Control and scratch space remain bounded even between block boundaries.
def Space (K : Nat) (s : State A) := s.code.length + s.temp.length ≤ K

theorem step_bounds {rom : ROM} {K : Nat} (bd : ∀ q, (rom q).length ≤ K)
    (s : State A) (e : Space K s) :
    Space K (tick rom s) ∧ (tick rom s).mem.next ≤ s.mem.next + 1 := by
  rcases s with ⟨is,h,x,st⟩
  simp only [Space,tick] at *
  split <;> simp_all only [State.mk.injEq] <;>
    (try simp_all only [List.length_cons,List.length_nil,Nat.add_zero,store]) <;>
    constructor <;> first | exact True.intro | omega

theorem bounds {rom : ROM} {K : Nat} (bd : ∀ q, (rom q).length ≤ K)
    (s : State A) (e : Space K s) (i : Nat) :
    Space K (run (tick rom) i s) ∧ (run (tick rom) i s).mem.next ≤ s.mem.next + i := by
  induction i generalizing s with
  | zero => exact ⟨e,Nat.le_refl _⟩
  | succ i ih =>
    obtain ⟨u,v⟩ := step_bounds bd s e
    obtain ⟨j,k⟩ := ih _ u
    exact ⟨j,by rw [run]; omega⟩

end QP.RAM
