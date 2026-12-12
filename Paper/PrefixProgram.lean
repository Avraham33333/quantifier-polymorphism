import Paper.WordMachine
import QuantifierPolymorphism.Gadget

/-! The two tree passes are one fixed program with two modes. All frames,
lists, input nodes, result nodes and intermediate tables use the same
two-word allocation primitive. The input is the word, cutoff and explicit
tree. There are no precomputed subtree answers in the input. -/
namespace QP.RAM
set_option autoImplicit false
variable {A B : Type}
open Expr Phase

def L := Expr.field false
def R := Expr.field true
def nilE := lit .nil
def other := lit (.bit false)
def args (e x k : Expr) := pair e (pair x k)
def env := L root
def arg := L (R root)
def cont := R (R root)
def value := L root
def frame := R (R root)
def tabRow (x : Expr) := R (L x)
def nextEnv (e : Expr) := pair (R (L e)) (pred (R e))

-- In the upwards pass the environment is (word pointer, cutoff).
-- In the downwards pass it also contains the inherited Boolean map.
def cut : Phase → Expr
  | .up => L env
  | .down => R (L env)

def terminal : Phase → Expr
  | .up => pair (pair (L arg) (lit (.row ⟨true,false,true,false,false⟩))) nilE
  | .down => pair (pair (L (L arg)) (alu .mark (R env) (tabRow arg))) nilE

def initial : Phase → Expr
  | .up => pair nilE (alu .seed (L (L env)) nilE)
  | .down => nilE

def descend : Phase → Expr
  | .up => nextEnv env
  | .down => pair (nextEnv (L env))
      (alu .pass (alu .prepare (R env) (L (L (L env)))) (tabRow (L arg)))

-- A completed list carries the six reductions as a single finite tag
-- on the way up. On the way down it contains just the output pointers.
def gather : Phase → Expr
  | .up => pair (pair (L frame) (L value))
      (alu .extend (tabRow (L frame)) (R value))
  | .down => pair (L frame) value

def makeNode : Phase → Expr
  | .up => pair (pair (L (L (R frame))) (alu .finish (R (L frame)) (R value))) (L value)
  | .down => pair (pair (L (L (L (R frame)))) other) value

def program : Program
  | .boot => .go (.visit .up) (args (L root) (R root) (pair nilE (L root)))
  | .visit p => .branch (cut p) (.leaf p) (.enter p)
  | .leaf p => .go (.back p) (pair (terminal p) cont)
  | .enter p => .go (.kids p) (args env (R arg) (pair nilE root))
  | .kids p => .branch arg (.empty p) (.child p)
  | .empty p => .go (.give p) (pair (initial p) cont)
  | .child p => .go (.visit p) (args (descend p) (L arg)
      (pair other (args env (R arg) cont)))
  | .back p => .branch (L (R root)) (.done p) (.resume p)
  | .resume p => .go (.kids p) (args (L frame) (L (R frame))
      (pair other (pair value (R (R frame)))))
  | .give p => .branch (L (R root)) (.node p) (.cons p)
  | .cons p => .go (.give p) (pair (gather p) (R frame))
  | .node p => .go (.back p) (pair (makeNode p) (R (R frame)))
  | .done .up => .go (.visit .down) (args (pair frame (lit (.fn (false,true)))) value
      (pair nilE (alu .gap (tabRow value) nilE)))
  | .done .down => .go .halt (pair frame value)
  | .halt => .stop

-- The size is computed from the actual compiled instruction lists.
theorem block_bound (q : PC) : (code program q).length ≤ 55 := by
  cases q <;> (try rename_i p; cases p) <;> decide

abbrev nilV : Val A := atom .nil
abbrev tagV : Val A := atom (.bit false)
def triple (e x k : Val A) := Val.pair e (.pair x k)
def call (p : Phase) (e x k : Val A) := (PC.visit p,triple e x k)
def ret (p : Phase) (y k : Val A) := (PC.back p,Val.pair y k)
def loop (p : Phase) (e l k : Val A) := (PC.kids p,triple e l k)
def give (p : Phase) (y k : Val A) := (PC.give p,Val.pair y k)
def kNode (e x k : Val A) := Val.pair nilV (triple e x k)
def kHead (e l k : Val A) := Val.pair tagV (triple e l k)
def kTail (y k : Val A) := Val.pair tagV (.pair y k)

abbrev Path (n : Nat) (x y : PC × Val A) := Within (step program) n x y
def stopping (p : Phase) (e x k : Val A) :=
  emptyTag (eval (triple e x k) (cut p)).view

theorem atLeaf (p : Phase) (e x k : Val A) (test : stopping p e x k = true) :
    Path 2 (call p e x k) (ret p (eval (triple e x k) (terminal p)) k) := by
  have a : step program (call p e x k) = (.leaf p,triple e x k) := by
    unfold stopping at test
    simp only [call,step,program,test,ite_true]
  exact chain (one a) (one rfl)

theorem atNode (p : Phase) (e x k y : Val A) (test : stopping p e x k = false)
    {n : Nat} (kids : Path n (loop p e (x.field true) (kNode e x k)) (give p y (kNode e x k))) :
    Path (2+n+2) (call p e x k)
      (ret p (eval (.pair y (kNode e x k)) (makeNode p)) k) := by
  have a : step program (call p e x k) = (.enter p,triple e x k) := by
    unfold stopping at test
    simp [call,step,program,test]
  exact chain (chain (chain (one a) (one rfl)) kids) ⟨2,Nat.le_refl _,rfl⟩

theorem atNil (p : Phase) (e k : Val A) :
    Path 2 (loop p e nilV k) (give p (eval (triple e nilV k) (initial p)) k) :=
  ⟨2,Nat.le_refl _,rfl⟩

theorem atCons (p : Phase) (e x l k y z : Val A) {n m : Nat}
    (hd : Path n (call p (eval (triple e (.pair x l) k) (descend p)) x (kHead e l k))
      (ret p y (kHead e l k)))
    (tl : Path m (loop p e l (kTail y k)) (give p z (kTail y k))) :
    Path (2+n+2+m+2) (loop p e (.pair x l) k)
      (give p (eval (.pair z (kTail y k)) (gather p)) k) := by
  exact chain (chain (chain (chain ⟨2,Nat.le_refl _,rfl⟩ hd) ⟨2,Nat.le_refl _,rfl⟩) tl)
    ⟨2,Nat.le_refl _,rfl⟩

def pack (xs : List (Val A)) := xs.foldr Val.pair nilV

def tree (f : B → Val A) : Tree B → Val A
  | .node x ts => .pair (f x) (pack (ts.map (tree f)))

def lab (a : A) : Val A := .data (.label a)
def raw (t : Tree A) := tree lab t
def table (t : Table A) := tree (fun x => .pair (lab x.1) (atom (.row x.2))) t
def marked (t : Tree (A × Bool)) := tree (fun x => .pair (lab x.1) (atom (.bit x.2))) t

theorem raw_node (a : A) (ts : List (Tree A)) :
    raw (.node a ts) = .pair (lab a) (pack (ts.map raw)) := by
  unfold raw; rw [tree]

theorem table_node (a : A) (b : Row) (ts : List (Table A)) :
    table (.node (a,b) ts) = .pair (.pair (lab a) (atom (.row b))) (pack (ts.map table)) := by
  unfold table; rw [tree]

theorem marked_node (a : A) (b : Bool) (ts : List (Tree (A × Bool))) :
    marked (.node (a,b) ts) = .pair (.pair (lab a) (atom (.bit b))) (pack (ts.map marked)) := by
  unfold marked; rw [tree]

def context (w : Word) (r : Nat) : Val A :=
  .pair (pack (w.map (fun c => atom (.role c)))) (.data (.num r))
def inheritMap (w : Word) (r : Nat) (p : Bits) : Val A :=
  .pair (context w r) (atom (.fn p))
def input (w : Word) (r : Nat) (t : Tree A) := Val.pair (context w r) (raw t)
def output (z : Bool × Tree (A × Bool)) := Val.pair (atom (.bit z.1)) (marked z.2)

def aggregate (c : Role) : List (Table A) → Sums
  | [] => seed c
  | t::ts => extend c t.val.2 (aggregate c ts)

theorem fold_cons (u : Bool) (f : B → Bool) (x : B) (xs : List B) :
    foldQ u (x::xs) f = combine u (f x) (foldQ u xs f) := by
  cases u <;> simp [foldQ,combine]

theorem aggregate_eq (c : Role) (ts : List (Table A)) :
    aggregate c ts =
      ⟨foldQ (mode true c) ts (fun t => t.val.2.tt),
       foldQ (mode true c) ts (fun t => t.val.2.tf),
       foldQ (mode false c) ts (fun t => t.val.2.ft),
       foldQ (mode false c) ts (fun t => t.val.2.ff),
       ts.any (fun t => t.val.2.gap),ts.all (fun t => t.val.2.gap)⟩ := by
  induction ts with
  | nil => cases c <;> rfl
  | cons t ts ih =>
    simp only [aggregate,ih,extend,fold_cons,List.any_cons,List.all_cons]

theorem row_ok (c : Role) (r : Nat) (ts : List (Table A)) :
    finish c (r == 0) (aggregate c ts) = stepRow c r ts := by
  rw [aggregate_eq]
  cases r <;> cases c <;> rfl

def batch (c : Role) (ts : List (Table A)) : Val A :=
  .pair (pack (ts.map table)) (atom (.acc c (aggregate c ts)))

theorem gather_up (c : Role) (t : Table A) (ts : List (Table A)) (k : Val A) :
    eval (.pair (batch c ts) (kTail (table t) k)) (gather .up) = batch c (t::ts) := by
  rcases t with ⟨⟨a,b⟩,cs⟩
  rw [table_node]
  simp only [batch,List.map_cons,table_node]
  rfl

-- The machine fuses the six scans. The original list traversal alone
-- covers all list control, including return and construction of each cell.
theorem upward (w : Word) (r : Nat) (t : Tree A) (k : Val A) :
    Path (6*(Cost.up w r t).ticks) (call .up (context w r) (raw t) k)
      (ret .up (table (Cost.up w r t).val) k) := by
  induction w generalizing r t k with
  | nil =>
    cases t with
    | node a ts =>
      rw [raw_node,Cost.up]
      simp only [table_node,Tree.val]
      exact widen (atLeaf .up _ _ _ rfl) (by decide)
  | cons c w ih =>
    have lists (ts : List (Tree A)) (j : Val A) :
        Path (6*(Cost.collect (Cost.up w (r-1)) ts).ticks)
          (loop .up (context (c::w) r) (pack (ts.map raw)) j)
          (give .up (batch c (Cost.collect (Cost.up w (r-1)) ts).val) j) := by
      induction ts generalizing j with
      | nil => exact widen (atNil .up _ _) (by simp [Cost.collect])
      | cons a ts hl =>
        let rest := pack (ts.map raw)
        let y := (Cost.up w (r-1) a).val
        have g := atCons .up (context (c::w) r) (raw a) rest j (table y) _
          (ih (r-1) a (kHead (context (c::w) r) rest j)) (hl (kTail (table y) j))
        rw [gather_up] at g
        rw [Cost.collect]
        exact widen g (by dsimp; omega)
    cases t with
    | node a ts =>
      rw [raw_node,Cost.up]
      simp only [Tree.kids,Tree.val,Cost.row_eq,table_node]
      let cs := (Cost.collect (Cost.up w (r-1)) ts).val
      let x := Val.pair (lab a) (pack (ts.map raw))
      have g := atNode .up (context (c::w) r) x k (batch c cs) rfl
        (lists ts (kNode (context (c::w) r) x k))
      rw [← row_ok]
      exact widen g (by omega)

theorem downward (w : Word) (r : Nat) (hr : r ≤ w.length)
    (p : Bits) (t : Table A) (k : Val A) :
    Path (6*(Cost.downPass w r p t).ticks) (call .down (inheritMap w r p) (table t) k)
      (ret .down (marked (Cost.downPass w r p t).val) k) := by
  induction r generalizing w p t k with
  | zero =>
    rcases t with ⟨⟨a,b⟩,ts⟩
    rw [table_node,Cost.downPass]
    simp only [marked_node,Tree.val]
    exact widen (atLeaf .down _ _ _ rfl) (by decide)
  | succ r ih =>
    cases w with
    | nil => simp at hr
    | cons c w =>
      have hr' := Nat.le_of_succ_le_succ hr
      let f := fun s : Table A => Cost.downPass w r (pass p c s.val.2.gap) s
      let e : Val A := inheritMap (c::w) (r+1) p
      have lists (ts : List (Table A)) (j : Val A) :
          Path (6*(Cost.collect f ts).ticks) (loop .down e (pack (ts.map table)) j)
            (give .down (pack ((Cost.collect f ts).val.map marked)) j) := by
        induction ts generalizing j with
        | nil => exact widen (atNil .down _ _) (by simp [Cost.collect])
        | cons a ts hl =>
          rcases a with ⟨⟨v,d⟩,ss⟩
          let a : Table A := .node (v,d) ss
          let rest := pack (ts.map table)
          let y := marked (f a).val
          have hd := ih w hr' (pass p c d.gap) a (kHead e rest j)
          have g := atCons .down e (table a) rest j y _ (n:=6*(f a).ticks)
            (by unfold a at *; rw [table_node] at *; exact hd) (hl (kTail y j))
          rw [Cost.collect]
          exact widen g (by dsimp [f,a]; omega)
      rcases t with ⟨⟨a,b⟩,ts⟩
      rw [table_node,Cost.downPass]
      simp only [Tree.kids,Tree.val,marked_node]
      let x := Val.pair (.pair (lab a) (atom (.row b))) (pack (ts.map table))
      have g := atNode .down e x k _ rfl (lists ts (kNode e x k))
      exact widen g (by change 2 + 6*(Cost.collect f ts).ticks + 2 ≤ 6*(1+(Cost.collect f ts).ticks); omega)

theorem passes (w : Word) (r : Nat) (t : Tree A) (hr : r ≤ w.length) :
    Path (6*(Cost.algorithm w r t).ticks) (.boot,input w r t)
      (.halt,output (Cost.algorithm w r t).val) := by
  let e : Val A := context w r
  let z := (Cost.up w r t).val
  let y := (Cost.downPass w r (false,true) z).val
  let k := Val.pair nilV e
  let j := Val.pair nilV (atom (.bit z.val.2.gap)) (A:=A)
  have s : Path 1 (.boot,input w r t) (call .up e (raw t) k) := ⟨1,Nat.le_refl _,rfl⟩
  have a := upward w r t k
  have b : Path 2 (ret .up (table z) k) (call .down (inheritMap w r (false,true)) (table z) j) := by
    unfold j
    rcases z with ⟨⟨v,d⟩,ts⟩
    rw [table_node]
    exact ⟨2,Nat.le_refl _,rfl⟩
  have c := downward w r hr (false,true) z j
  have d : Path 2 (ret .down (marked y) j) (.halt,output (Cost.algorithm w r t).val) :=
    ⟨2,Nat.le_refl _,rfl⟩
  exact widen (chain (chain (chain (chain s a) b) c) d) (by dsimp [Cost.algorithm,z]; omega)

end QP.RAM
