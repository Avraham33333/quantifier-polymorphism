import Paper.Programs

/- Three work stacks. A test can see only the three current symbols.
Every elementary instruction changes at most one cell per stack. -/
namespace Physical
open BitModel
set_option autoImplicit false
abbrev Sym := Option Bool
abbrev S := List Sym
structure Bank (α : Type) where
  a : α
  b : α
  c : α
deriving DecidableEq
abbrev Mem := Bank S
abbrev View := Bank Sym
def look (l : S) : Sym := l.headD none
def see (s : Mem) : View := ⟨look s.a,look s.b,look s.c⟩
inductive Op where
  | hold
  | pop
  | push (t : Sym)
deriving DecidableEq
open Op
def applyOp : Op → S → S
  | hold, s => s
  | pop, s => s.tail
  | push a, s => a::s
def act (v : Bank Op) (s : Mem) : Mem :=
  ⟨applyOp v.a s.a,applyOp v.b s.b,applyOp v.c s.c⟩
abbrev Test := View → Bool
inductive Code where
  | do1 (op : View → Bank Op)
  | seq (p q : Code)
  | cond (b : Test) (p q : Code)
  | loop (b : Test) (p : Code)
open Code

inductive Exec : Code → Mem → Mem → Nat → Prop where
  | instr {f s} : Exec (.do1 f) s (act (f (see s)) s) 1
  | chain {p q s t u k l} : Exec p s t k → Exec q t u l → Exec (.seq p q) s u (k+l)
  | yes {g p q s t k} : g (see s)=true → Exec p s t k → Exec (.cond g p q) s t (1+k)
  | no {g p q s t k} : g (see s)=false → Exec q s t k → Exec (.cond g p q) s t (1+k)
  | done {g p s} : g (see s)=false → Exec (.loop g p) s s 1
  | more {g p s t u k l} : g (see s)=true → Exec p s t k → Exec (.loop g p) t u l →
      Exec (.loop g p) s u (1+k+l)
  | weaken {p s t k l} : Exec p s t k → k ≤ l → Exec p s t l

theorem Exec.length {p s t k} (h : Exec p s t k) : t.a.length ≤ s.a.length + k := by
  induction h with
  | @instr f s => simp only [act]; cases (f (see s)).a <;> simp [applyOp] <;> omega
  | _ => omega

def word (x : Bits) (a : S) : S := x.map some ++ none::a
theorem word_rev (x : Bits) (a : S) : word x.reverse a = (x.map some).reverse ++ none::a := by
  simp [word]
@[simp] theorem wcons (h : Bool) (x : Bits) (a : S) : word (h::x) a=some h::word x a := rfl
@[simp] theorem wnil (a : S) : word [] a=none::a := rfl
theorem wapp (x y : Bits) (a : S) : word (x++y) a=x.map some ++ word y a := by simp [word]
def put (x : Bits) (s : Mem) : Mem := ⟨word x s.a,s.b,s.c⟩

def skip : Code := do1 fun _ => ⟨hold,hold,hold⟩
def literal (x y z : Op) := do1 fun _ => ⟨x,y,z⟩
def delA := literal pop hold hold
def addA (s : Sym) := literal (push s) hold hold
def aTest : Test := fun v => v.a.isSome
def bTest : Test := fun v => v.b.isSome
def cTest : Test := fun v => v.c.isSome

def dropA := loop aTest delA
def ac := loop aTest (do1 fun v => ⟨pop,hold,push v.a⟩)
def ab := loop aTest (do1 fun v => ⟨pop,push v.a,hold⟩)
def abc := loop aTest (do1 fun v => ⟨pop,push v.a,push v.a⟩)
def ba := loop bTest (do1 fun v => ⟨push v.b,pop,hold⟩)
def ca := loop cTest (do1 fun v => ⟨push v.c,hold,pop⟩)
theorem dropA_ok (x : Bits) (a b c : S) :
    Exec dropA ⟨word x a,b,c⟩ ⟨none::a,b,c⟩ (2*x.length+1) := by
  induction x with
  | nil => exact .done rfl
  | cons h x ih =>
    refine .weaken (.more rfl .instr ih) ?_
    simp; omega
theorem ac_ok (x : Bits) (a b c : S) :
    Exec ac ⟨word x a,b,c⟩ ⟨none::a,b,((x.map some).reverse ++ c)⟩ (2*x.length+1) := by
  induction x generalizing a b c with
  | nil => exact .done rfl
  | cons h x ih =>
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine .weaken (.more rfl .instr (ih a b (some h::c))) ?_
    simp; omega
theorem ab_ok (x : Bits) (a b c : S) :
    Exec ab ⟨word x a,b,c⟩ ⟨none::a,((x.map some).reverse ++ b),c⟩ (2*x.length+1) := by
  induction x generalizing a b c with
  | nil => exact .done rfl
  | cons h x ih =>
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine .weaken (.more rfl .instr (ih a (some h::b) c)) ?_
    simp; omega
theorem abc_ok (x : Bits) (a b c : S) :
    Exec abc ⟨word x a,b,c⟩ ⟨none::a,((x.map some).reverse ++ b),((x.map some).reverse ++ c)⟩ (2*x.length+1) := by
  induction x generalizing a b c with
  | nil => exact .done rfl
  | cons h x ih =>
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine .weaken (.more rfl .instr (ih a (some h::b) (some h::c))) ?_
    simp; omega
theorem ba_ok (x : Bits) (a b c : S) :
    Exec ba ⟨a,word x b,c⟩ ⟨((x.map some).reverse ++ a),none::b,c⟩ (2*x.length+1) := by
  induction x generalizing a b c with
  | nil => exact .done rfl
  | cons h x ih =>
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine .weaken (.more rfl .instr (ih (some h::a) b c)) ?_
    simp; omega
theorem ca_ok (x : Bits) (a b c : S) :
    Exec ca ⟨a,b,word x c⟩ ⟨((x.map some).reverse ++ a),b,none::c⟩ (2*x.length+1) := by
  induction x generalizing a b c with
  | nil => exact .done rfl
  | cons h x ih =>
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine .weaken (.more rfl .instr (ih (some h::a) b c)) ?_
    simp; omega

theorem returnC (x y : Bits) (a b c : S) :
    Exec ca ⟨word y a,b,word x.reverse c⟩ ⟨word (x++y) a,b,none::c⟩ (2*x.length+1) := by
  simpa only [List.map_reverse,List.reverse_reverse,List.length_reverse,wapp] using
    ca_ok x.reverse (word y a) b c
theorem returnB (x : Bits) (a b c : S) :
    Exec ba ⟨none::a,word x.reverse b,c⟩ ⟨word x a,none::b,c⟩ (2*x.length+1) := by
  simpa only [List.map_reverse,List.reverse_reverse,List.length_reverse,word] using
    ba_ok x.reverse (none::a) b c
def prepare := seq (literal hold (push none) (push none)) (seq abc ca)
theorem prepare_ok (x : Bits) (a b c : S) :
    Exec prepare ⟨word x a,b,c⟩ ⟨word x a,word x.reverse b,none::c⟩ (4*x.length+3) := by
  have h := abc_ok x a (none::b) (none::c)
  rw [←word_rev,←word_rev] at h
  have r := returnC x [] a (word x.reverse b) c
  rw [List.append_nil] at r
  exact .weaken (.chain .instr (.chain h r)) (by omega)

def fork (p q : Code) :=
  seq prepare (seq p (seq ac (seq ba (seq (literal hold pop hold) q))))
def Run (p : Code) (x y : Bits) (k : Nat) :=
  ∀ a b c, Exec p ⟨word x a,b,c⟩ ⟨word y a,b,c⟩ k
theorem Run.out {p x y k} (h : Run p x y k) : y.length ≤ x.length+k := by
  have e := (h [] [] []).length
  simp only [word,List.length_append,List.length_map,List.length_cons,List.length_nil] at e
  omega

theorem fork_ok {p q x y z k l} (h : Run p x y k) (g : Run q x z l) (a b c : S) :
    Exec (fork p q) ⟨word x a,b,c⟩ ⟨word z a,b,word y.reverse c⟩ (8*x.length+3*k+l+10) := by
  have m := ac_ok y a (word x.reverse b) (none::c)
  rw [←word_rev] at m
  refine .weaken (.chain (prepare_ok x a b c) (.chain (h _ _ _)
    (.chain m (.chain (returnB x a b _) (.chain .instr (g _ _ _)))))) ?_
  have := h.out
  omega

def pushAll : Bits → Code
  | [] => skip
  | x::xs => seq (pushAll xs) (addA (some x))
theorem pushAll_ok (x : Bits) (a b c : S) :
    Exec (pushAll x) ⟨a,b,c⟩ ⟨x.map some ++ a,b,c⟩ (x.length+1) := by
  induction x with
  | nil => exact .instr
  | cons x xs ih => exact .chain ih .instr

variable {X Y : Type}
def Poly (u v : X → Bits) : Prop := ∃ p k, Bound k ∧ ∀ x, Run p (u x) (v x) (k (u x).length)
namespace Poly
variable {u v w z : X → Bits}
theorem input : Poly u u := ⟨skip,_,.num 1,fun _ _ _ _ => .instr⟩
theorem const (l : Bits) : Poly u (fun _ => l) := by
  refine ⟨seq dropA (pushAll l),_,.add (.mul (.num 2) .var) (.num (l.length+2)),?_⟩
  intro x a b c
  exact .weaken (.chain (dropA_ok _ _ _ _) (pushAll_ok _ _ _ _)) (by omega)
theorem re (h : Poly u v) (f : Y → X) : Poly (u ∘ f) (v ∘ f) := by
  obtain ⟨p,k,b,g⟩ := h; exact ⟨p,k,b,fun y => g (f y)⟩
theorem thenP (h : Poly u v) (g : Poly v w) : Poly u w := by
  obtain ⟨p,k,b,r⟩ := h
  obtain ⟨q,l,d,s⟩ := g
  refine ⟨seq p q,_,.add b (d.sub (.add .var b)),fun x a m n => ?_⟩
  exact .weaken (.chain (r x a m n) (s x a m n)) (Nat.add_le_add_left (d.mono (r x).out) _)
theorem cat (h : Poly u v) (g : Poly u w) : Poly u (fun x => v x ++ w x) := by
  obtain ⟨p,k,b,r⟩ := h
  obtain ⟨q,l,d,s⟩ := g
  refine ⟨seq (fork p q) (seq ca (literal hold hold pop)),_,
    .add (.add (.mul (.num 10) .var) (.mul (.num 5) b)) (.add d (.num 12)),?_⟩
  intro x a m n
  refine .weaken (.chain (fork_ok (r x) (s x) a m n) (.chain (returnC _ _ _ _ _) .instr)) ?_
  have := (r x).out
  omega

theorem branch {b : X → Bool} (h : Poly u (fun x => [b x]))
    (g : Poly (fun x : {x // b x = true} => u x) (fun x => v x))
    (j : Poly (fun x : {x // b x = false} => u x) (fun x => v x)) : Poly u v := by
  obtain ⟨p,k,c,r⟩ := h
  obtain ⟨q,l,d,s⟩ := g
  obtain ⟨t,m,e,a⟩ := j
  let clean := seq (literal hold hold pop) (literal hold hold pop)
  refine ⟨seq (fork p skip) (cond (fun w => w.c.getD false) (seq clean q) (seq clean t)),_,
    .add (.add (.mul (.num 8) .var) (.mul (.num 3) c)) (.add (.num 14) (.add d e)),?_⟩
  intro x A B C
  have start := fork_ok (r x) (q:=skip) (z:=u x) (l:=1) (fun _ _ _ => .instr) A B C
  cases hb : b x
  · simp only [hb] at start
    exact .weaken (.chain start (.no rfl (.chain (.chain .instr .instr) (a ⟨x,hb⟩ A B C)))) (by simp only; omega)
  · simp only [hb] at start
    exact .weaken (.chain start (.yes rfl (.chain (.chain .instr .instr) (s ⟨x,hb⟩ A B C)))) (by simp only; omega)
end Poly
end Physical
