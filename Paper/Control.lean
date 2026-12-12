import Paper.Stacks
import Paper.Finite

namespace Physical
set_option autoImplicit false
structure Control where
  Q : Type
  finite : Fintype Q
  entry : Q
  delta : Q → View → Option Q × Bank Op
attribute [instance] Control.finite

def idle : Bank Op := ⟨.hold,.hold,.hold⟩
theorem idle_ok (s : Mem) : act idle s=s := rfl

/-- A finite control graph. None denotes the return address. -/
inductive Walk (m : Control) : Option m.Q → Mem → Mem → Nat → Prop where
  | done {s n} : Walk m none s s n
  | step {q s t n u k} : m.delta q (see s)=(u,k) →
      Walk m u (act k s) t n → Walk m (some q) s t (1+n)
  | slack {q s t n k} : Walk m q s t n → n ≤ k → Walk m q s t k

theorem Walk.plug {a b : Control} (f : a.Q → b.Q) (exit : Option b.Q)
    (g : ∀ q v, b.delta (f q) v =
       (((a.delta q v).1.map f).orElseD exit,(a.delta q v).2))
    {q s t u n k} (h : Walk a q s t n) (z : Walk b exit t u k) :
    Walk b ((q.map f).orElseD exit) s u (n+k) := by
  induction h with
  | done => exact .slack z (Nat.le_add_left _ _)
  | @step q s t n w op e _ ih =>
    rw [Nat.add_assoc]
    apply Walk.step (u:=(w.map f).orElseD exit) (k:=op)
    · rw [g,e]
    · exact ih z
  | slack _ l ih => exact .slack (ih z) (Nat.add_le_add_right l _)

def series (a b : Control) : Control where
  Q := a.Q ⊕ b.Q
  finite := inferInstance
  entry := .inl a.entry
  delta := fun q v => match q with
    | .inl t => (((a.delta t v).1.map Sum.inl).orElseD (some (.inr b.entry)),(a.delta t v).2)
    | .inr t => (((b.delta t v).1.map Sum.inr).orElseD none,(b.delta t v).2)
def choice (g : Test) (a b : Control) : Control where
  Q := Option (a.Q ⊕ b.Q)
  finite := inferInstance
  entry := none
  delta := fun q v => match q with
    | none => (some (some (if g v then .inl a.entry else .inr b.entry)),idle)
    | some (.inl t) => (((a.delta t v).1.map (fun x => some (.inl x))).orElseD none,(a.delta t v).2)
    | some (.inr t) => (((b.delta t v).1.map (fun x => some (.inr x))).orElseD none,(b.delta t v).2)
def repeatWhile (g : Test) (a : Control) : Control where
  Q := Option a.Q
  finite := inferInstance
  entry := none
  delta := fun q v => match q with
    | none => (if g v then some (some a.entry) else none,idle)
    | some t => (((a.delta t v).1.map some).orElseD (some none),(a.delta t v).2)
def control : Code → Control
  | .do1 f => ⟨Unit,inferInstance,(),fun _ v => (none,f v)⟩
  | .seq p q => series (control p) (control q)
  | .cond b p q => choice b (control p) (control q)
  | .loop b p => repeatWhile b (control p)

theorem series_ok {a b : Control} {s t u : Mem} {n k : Nat}
    (p : Walk a (some a.entry) s t n) (q : Walk b (some b.entry) t u k) :
    Walk (series a b) (some (series a b).entry) s u (n+k) := by
  have tail : Walk (series a b) (some (Sum.inr b.entry)) t u (k+0) :=
    Walk.plug (b:=series a b) Sum.inr none (fun _ _ => rfl) q .done
  exact Walk.plug (b:=series a b) Sum.inl (some (Sum.inr b.entry)) (fun _ _ => rfl) p tail

theorem finite_control {p s t k} (h : Exec p s t k) :
    Walk (control p) (some (control p).entry) s t k := by
  induction h with
  | instr => exact .step (n:=0) rfl .done
  | chain _ _ m n => exact series_ok m n
  | @yes g a b s t k e _ m =>
    rw [control]
    let A := control a
    let B := control b
    refine .step (k:=idle) (u:=some (some (Sum.inl A.entry))) ?_ ?_
    · simp [choice,e,A]
    · exact Walk.plug (b:=choice g A B) (fun x => some (Sum.inl x)) none (fun _ _ => rfl) m
        (Walk.done (n:=0))
  | @no g a b s t k e _ m =>
    rw [control]
    let A := control a
    let B := control b
    refine .step (k:=idle) (u:=some (some (Sum.inr B.entry))) ?_ ?_
    · simp [choice,e,B]
    · exact Walk.plug (b:=choice g A B) (fun x => some (Sum.inr x)) none (fun _ _ => rfl) m
        (Walk.done (n:=0))
  | @done g p s e =>
    rw [control]
    refine .step (n:=0) (k:=idle) (u:=none) ?_ .done
    simp [repeatWhile,e]
  | @more g p s t u k l e _ _ m n =>
    rw [control,Nat.add_assoc]
    let A := control p
    refine .step (k:=idle) (u:=some (some A.entry)) ?_ ?_
    · simp [repeatWhile,e,A]
    · exact Walk.plug (b:=repeatWhile g A) some (some none) (fun _ _ => rfl) m n
  | weaken _ e m => exact .slack m e
end Physical
