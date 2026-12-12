import Paper.Streams
namespace Physical
open BitModel Code Op
set_option autoImplicit false
variable {X Y : Type}

def feed (p q : Code) := seq prepare (seq (literal hold hold pop)
  (seq p (seq ac (seq ba (seq (literal hold pop hold) q)))))
theorem feed_ok {p q x y z k l} (h : Run p x y k) (g : Run q x z l) (a b c : S) :
    Exec (feed p q) ⟨word x a,b,c⟩ ⟨word z a,b,(y.map some).reverse++c⟩
       (8*x.length+3*k+l+11) := by
  have m := ac_ok y a (word x.reverse b) c
  refine .weaken (.chain (prepare_ok x a b c) (.chain .instr (.chain (h _ _ _)
    (.chain m (.chain (returnB x a b _) (.chain .instr (g _ _ _))))))) ?_
  have := h.out
  omega

def live (g : Sym → Bool) (x : Bits) := g x.head?
theorem see_live (g : Sym → Bool) (x : Bits) (a : S) :
    g (look (word x a))=live g x := by cases x <;> rfl

theorem scan_run {u v : X → Bits} {g : Sym → Bool}
    {p q r : Code} {k m H : Nat} {a b c : S}
    (step : ∀ x, (u x).length ≤ H → live g (u x)=true → ∃ y z, (u y).length < (u x).length ∧
      v x = z ++ v y ∧ Run p (u x) z k ∧ Run q (u x) (u y) m)
    (stop : ∀ x, (u x).length ≤ H → live g (u x)=false → Run r (u x) (v x) m)
    (x : X) (e : (u x).length ≤ H) :
    ∃ y o, Exec (loop (fun s => g s.a) (feed p q)) ⟨word (u x) a,b,c⟩
        ⟨word (u y) a,b,(o.map some).reverse++c⟩
        ((u x).length*(8*H+3*k+m+12)+1) ∧
       Run r (u y) (v y) m ∧ v x=o++v y ∧
       o.length ≤ (u x).length*(H+k) := by
  induction hn : (u x).length using Nat.strongRecOn generalizing x c with
  | ind n ih =>
    cases t : live g (u x)
    · exact ⟨x,[],.weaken (.done ((see_live g _ _).trans t)) (by omega),stop x e t,rfl,by simp⟩
    obtain ⟨y,z,d,j,f,s⟩ := step x e t
    obtain ⟨w,o,h,rw1,i,l⟩ := ih _ (by omega : (u y).length < n)
      y (c:=(z.map some).reverse++c) (by omega) rfl
    refine ⟨w,z++o,?_,rw1,by rw [j,i,List.append_assoc],?_⟩
    · simp only [List.map_append,List.reverse_append,List.append_assoc]
      refine .weaken (.more ((see_live g _ _).trans t) (feed_ok f s _ _ _) h) ?_
      have hh := Nat.mul_le_mul_right (8*H+3*k+m+12) (show (u y).length+1 ≤ n by omega)
      rw [Nat.succ_mul] at hh
      omega
    · rw [List.length_append]
      have hh := Nat.mul_le_mul_right (H+k) (show (u y).length+1 ≤ n by omega)
      rw [Nat.succ_mul] at hh
      have := f.out
      omega

namespace Poly
variable {u v w : X → Bits}
theorem scan (g : Sym → Bool) (start next : Y → X) (emit : Y → Bits)
    (hit : ∀ x, live g (u x)=true → ∃ y, x=start y)
    (dec : ∀ y, (u (next y)).length < (u (start y)).length)
    (out : ∀ y, v (start y)=emit y ++ v (next y))
    (emitP : Poly (u ∘ start) emit)
    (nextP : Poly (u ∘ start) (u ∘ next))
    (endP : Poly (fun x : {x // live g (u x)=false} => u x) (fun x => v x)) :
    Poly u v := by
  obtain ⟨p,k,hp,P⟩ := emitP
  obtain ⟨q,m,hq,Q⟩ := nextP
  obtain ⟨r,l,hr,R⟩ := endP
  let M := fun n => m n + l n
  have bm : Bound M := .add hq hr
  have total : Bound (fun n => n*(8*n+3*k n+M n+12)+1) :=
    .add (.mul .var (.add (.add (.add (.mul (.num 8) .var) (.mul (.num 3) hp)) bm) (.num 12))) (.num 1)
  refine ⟨seq (literal hold hold (push none))
    (seq (loop (fun s => g s.a) (feed p q)) (seq r (seq ca (literal hold hold pop)))),_,
    .add total (.add bm (.add (.mul (.num 2) (.mul .var (.add .var hp))) (.num 3))),?_⟩
  intro x a b c
  let H := (u x).length
  have step (i) (e : (u i).length ≤ H) (t : live g (u i)=true) :
      ∃ y z, (u y).length < (u i).length ∧ v i = z++v y ∧
        Run p (u i) z (k H) ∧ Run q (u i) (u y) (M H) := by
    obtain ⟨j,rfl⟩ := hit i t
    exact ⟨next j,emit j,dec j,out j,fun a b c => .weaken (P j a b c) (hp.mono e),
      fun a b c => .weaken (Q j a b c) (Nat.le_trans (hq.mono e) (Nat.le_add_right _ _))⟩
  have stop (i) (e : (u i).length ≤ H) (t : live g (u i)=false) :
      Run r (u i) (v i) (M H) :=
    fun a b c => .weaken (R ⟨i,t⟩ a b c) (Nat.le_trans (hr.mono e) (Nat.le_add_left _ _))
  obtain ⟨y,o,f,g1,h,l1⟩ := scan_run (a:=a) (b:=b) (c:=none::c) step stop x (Nat.le_refl H)
  rw [←word_rev] at f
  rw [h]
  refine .weaken (.chain .instr (.chain f (.chain (g1 _ _ _) (.chain (returnC _ _ _ _ _) .instr)))) ?_
  dsimp only [H] at *
  omega

theorem casesOf {b : X → Bool} (h : Poly u (fun x => [b x])) (f : Poly u v) (g : Poly u w) :
    Poly u (fun x => if b x then v x else w x) := by
  apply h.branch
  · exact (f.re Subtype.val).replace (by intro x; simp [x.property])
  · exact (g.re Subtype.val).replace (by intro x;simp [x.property])
theorem mapOut {w' z' : Y → Bits} (a : Poly u v) (h : ∀ y : Y, ∃ x, u x=w' y ∧ v x=z' y) : Poly w' z' := by
  obtain ⟨p,k,b,g⟩ := a
  refine ⟨p,k,b,fun y => ?_⟩
  obtain ⟨x,e,i⟩ := h y; rw [←e,←i];exact g x
theorem headBit (u : X → Bits) (f : Sym → Bool) :
    Poly u (fun x => [f (u x).head?]) := by
  refine ⟨Code.cond (fun v => f v.a) (seq dropA (pushAll [true]))
    (seq dropA (pushAll [false])),_,.add (.mul (.num 2) .var) (.num 4),?_⟩
  intro x a b c
  dsimp only
  cases e : f (u x).head?
  · exact .weaken (.no ((see_live f _ _).trans e) (.chain (dropA_ok _ _ _ _) (pushAll_ok _ _ _ _))) (by simp;omega)
  · exact .weaken (.yes ((see_live f _ _).trans e) (.chain (dropA_ok _ _ _ _) (pushAll_ok _ _ _ _))) (by simp;omega)
theorem tail (h : Poly u v) : Poly u (fun x => (v x).tail) := by
  apply h.thenP
  refine ⟨Code.cond aTest delA skip,_,.num 2,?_⟩
  intro x a b c
  dsimp only
  cases v x with
  | nil => exact .weaken (.no rfl .instr) (Nat.le_refl 2)
  | cons => exact .weaken (.yes rfl .instr) (Nat.le_refl 2)
end Poly
end Physical
