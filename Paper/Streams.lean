import Paper.Stacks
namespace Physical
open BitModel Code Op
set_option autoImplicit false
variable {X Y : Type}

def spit (f : Bool → Bits) := loop aTest
    (Code.cond (fun v => v.a.getD false)
       (seq delA (pushAllC (f true))) (seq delA (pushAllC (f false))))
where
  pushAllC : Bits → Code
    | [] => skip
    | b::bs => seq (literal hold hold (push (some b))) (pushAllC bs)

theorem spill (x : Bits) (a b c : S) :
    Exec (spit.pushAllC x) ⟨a,b,c⟩ ⟨a,b,(x.map some).reverse++c⟩ (x.length+1) := by
  induction x generalizing c with
  | nil => exact .instr
  | cons h x ih =>
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .weaken (.chain .instr (ih (some h::c))) (by simp;omega)

theorem spit_ok (f : Bool → Bits) (x : Bits) (a b c : S) :
    Exec (spit f) ⟨word x a,b,c⟩ ⟨none::a,b,((x.flatMap f).map some).reverse++c⟩
      (4*x.length+(x.flatMap f).length+1) := by
  induction x generalizing c with
  | nil => exact .done rfl
  | cons h x ih =>
    simp only [List.flatMap_cons,List.map_append,List.reverse_append,List.append_assoc]
    cases h
    · refine .weaken (.more rfl (.no rfl (.chain .instr (spill _ _ _ _))) (ih _)) ?_
      simp; omega
    · refine .weaken (.more rfl (.yes rfl (.chain .instr (spill _ _ _ _))) (ih _)) ?_
      simp; omega

def copyField := loop (fun v => v.a.getD false)
  (seq delA (do1 fun v => ⟨pop,hold,push v.a⟩))
def skipField := loop (fun v => v.a.getD false) (seq delA delA)

theorem copy_ok (x y : Bits) (a b c : S) :
    Exec copyField ⟨word (quoteBits x++y) a,b,c⟩
        ⟨some false::word y a,b,(x.map some).reverse++c⟩ (3*x.length+1) := by
  induction x generalizing c with
  | nil => exact .done rfl
  | cons h x ih =>
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .weaken (.more rfl (.chain .instr .instr) (ih (some h::c))) (by simp;omega)
theorem skip_ok (x y : Bits) (a b c : S) :
    Exec skipField ⟨word (quoteBits x++y) a,b,c⟩
        ⟨some false::word y a,b,c⟩ (3*x.length+1) := by
  induction x with
  | nil => exact .done rfl
  | cons h x ih => exact .weaken (.more rfl (.chain .instr .instr) ih) (by simp;omega)

def compareWhile := loop (fun v => v.a.isSome && decide (v.a=v.c)) (literal pop hold pop)
def dropC := loop cTest (literal hold hold pop)
theorem dropC_ok (x : Bits) (a b c : S) :
    Exec dropC ⟨a,b,word x c⟩ ⟨a,b,none::c⟩ (2*x.length+1) := by
  induction x with
  | nil => exact .done rfl
  | cons h x ih => exact .weaken (.more rfl .instr ih) (by simp;omega)
theorem cmp_ok (x y : Bits) (a b c : S) :
    ∃ u v : Bits, Exec compareWhile ⟨word x a,b,word y c⟩ ⟨word u a,b,word v c⟩ (2*x.length+1) ∧
    u.length ≤ x.length ∧ v.length ≤ y.length ∧
    decide (look (word u a)=look (word v c))=decide (x=y) := by
  induction x generalizing y with
  | nil =>
    refine ⟨[],y,.done rfl,by simp,by simp,?_⟩
    cases y <;> simp [look]
  | cons h x ih =>
    cases y with
    | nil => exact ⟨_,_,.weaken (.done rfl) (by omega),by omega,by omega,by simp [look]⟩
    | cons g y =>
      by_cases e : h=g
      · subst g
        obtain ⟨u,v,t,i,j,l⟩ := ih y
        refine ⟨u,v,.weaken (.more ?_ .instr t) (by simp;omega),by simp;omega,by simp;omega,?_⟩
        · simp [see,look]
        · simpa using l
      · refine ⟨_,_,.weaken (.done ?_) (by omega),by omega,by omega,?_⟩ <;> simp [see,look,e]

def cleanup (b : Bool) := seq dropA (seq dropC (literal (push (some b)) hold pop))
theorem cleanup_ok (x y : Bits) (d : Bool) (a b c : S) :
    Exec (cleanup d) ⟨word x a,b,word y c⟩ ⟨word [d] a,b,c⟩ (2*x.length+2*y.length+3) :=
  .weaken (.chain (dropA_ok _ _ _ _) (.chain (dropC_ok _ _ _ _) .instr)) (by omega)
def compareAll := seq compareWhile
  (Code.cond (fun v => decide (v.a=v.c)) (cleanup true) (cleanup false))
theorem compare_ok (x y : Bits) (a b c : S) :
    Exec compareAll ⟨word x a,b,word y c⟩ ⟨word [decide (x=y)] a,b,c⟩
    (4*x.length+2*y.length+5) := by
  obtain ⟨u,v,t,i,j,l⟩ := cmp_ok x y a b c
  cases e : decide (x=y)
  · rw [e] at l
    exact .weaken (.chain t (.no l (cleanup_ok _ _ _ _ _ _))) (by omega)
  · rw [e] at l
    exact .weaken (.chain t (.yes l (cleanup_ok _ _ _ _ _ _))) (by omega)

theorem qlen (x : Bits) : (quoteBits x).length = 1+2*x.length := by
  induction x <;> simp_all [quoteBits] <;> omega
def frame (x y : Bits) := quoteBits x ++ y
@[simp] theorem frame_len (x y : Bits) : (frame x y).length=1+2*x.length+y.length := by
  simp [frame,qlen]
namespace Poly
variable {u v w : X → Bits}
theorem replace (h : Poly u v) (e : ∀ x, v x=w x) : Poly u w :=
  (funext e : v=w) ▸ h
theorem bounded (h : Poly u v) : ∃ p, Bound p ∧ ∀ x, (v x).length ≤ p (u x).length := by
  obtain ⟨_,_,b,r⟩ := h; exact ⟨_,.add .var b,fun x => (r x).out⟩
theorem rev (h : Poly u v) : Poly u (fun x => (v x).reverse) := by
  apply h.thenP
  refine ⟨seq (literal hold (push none) hold) (seq ab
    (seq (literal hold hold (push none)) (seq (loop bTest (do1 fun v => ⟨hold,pop,push v.b⟩))
      (seq ca (literal hold pop pop))))),_,.add (.mul (.num 6) .var) (.num 6),?_⟩
  intro x a b c
  have bc (s : Bits) (r : S) :
      Exec (loop bTest (do1 fun v => ⟨hold,pop,push v.b⟩)) ⟨none::a,word s b,r⟩
        ⟨none::a,none::b,(s.map some).reverse++r⟩ (2*s.length+1) := by
    induction s generalizing r with
    | nil => exact .done rfl
    | cons d l ih =>
      simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact .weaken (.more rfl .instr (ih (some d::r))) (by simp;omega)
  have first := ab_ok (v x) a (none::b) c
  rw [←word_rev] at first
  have second := bc (v x).reverse (none::c)
  rw [←word_rev,List.reverse_reverse,List.length_reverse] at second
  have third := ca_ok (v x) (none::a) (none::b) c
  rw [←word_rev] at third
  exact .weaken (.chain .instr (.chain first (.chain .instr
    (.chain second (.chain third .instr))))) (by omega)
theorem flat (h : Poly u v) (f : Bool → Bits) : Poly u (fun x => (v x).flatMap f) := by
  apply h.thenP
  let k := (f true).length+(f false).length
  have aux (l : Bits) : (l.flatMap f).length ≤ k*l.length := by
    induction l with
    | nil => simp
    | cons a l ih => cases a <;> simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ] <;> unfold k at * <;> omega
  refine ⟨seq (literal hold hold (push none)) (seq (spit f) (seq ca (literal hold hold pop))),_,
    .add (.mul (.add (.num 4) (.mul (.num 3) (.num k))) .var) (.num 4),?_⟩
  intro x a b c
  have j := spit_ok f (v x) a b (none::c)
  rw [←word_rev] at j
  have r := returnC ((v x).flatMap f) [] a b c
  rw [List.append_nil] at r
  refine .weaken (.chain .instr (.chain j (.chain r .instr))) ?_
  rw [Nat.add_mul,Nat.mul_assoc];have := aux (v x);omega
theorem quote (h : Poly u v) : Poly u (fun x => quoteBits (v x)) := by
  apply ((h.flat (fun b => [true,b])).cat (const [false])).replace
  intro x;induction v x <;>simp_all [quoteBits]
theorem pair (h : Poly u v) (g : Poly u w) : Poly u (fun x => frame (v x) (w x)) := h.quote.cat g
theorem first (h : Poly u (fun x => frame (v x) (w x))) : Poly u v := by
  apply h.thenP
  refine ⟨seq (literal hold hold (push none)) (seq copyField (seq delA
    (seq dropA (seq ca (literal hold hold pop))))),_,.add (.mul (.num 3) .var) (.num 6),?_⟩
  intro x a b c
  have j := copy_ok (v x) (w x) a b (none::c)
  rw [←word_rev] at j
  have r := returnC (v x) [] a b c
  rw [List.append_nil] at r
  refine .weaken (.chain .instr (.chain j (.chain .instr (.chain (dropA_ok _ _ _ _) (.chain r .instr))))) ?_
  simp only [frame_len]; omega
theorem rest (h : Poly u (fun x => frame (v x) (w x))) : Poly u w := by
  apply h.thenP
  refine ⟨seq skipField delA,_,.add (.mul (.num 3) .var) (.num 2),?_⟩
  intro x a b c
  refine .weaken (.chain (skip_ok (v x) (w x) a b c) .instr) ?_
  simp only [frame_len]; omega
theorem eq (h : Poly u v) (g : Poly u w) : Poly u (fun x => [decide (v x=w x)]) := by
  obtain ⟨p,k,b,r⟩ := g.rev
  obtain ⟨q,l,d,s⟩ := h
  refine ⟨seq (fork p q) compareAll,_,.add (.add (.mul (.num 14) .var) (.mul (.num 5) b))
    (.add (.mul (.num 5) d) (.num 15)),?_⟩
  intro x a m n
  have t := fork_ok (r x) (s x) a m n
  simp only [List.reverse_reverse] at t
  refine .weaken (.chain t (compare_ok (v x) (w x) a m n)) ?_
  have := (r x).out;have := (s x).out
  simp only [List.length_reverse] at *; omega
end Poly
end Physical
