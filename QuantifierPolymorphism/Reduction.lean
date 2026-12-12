import QuantifierPolymorphism.Chains
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false
variable {A : Type}

def Split (F : Rel A) (p : A → Prop) :=
  (∀ e, ∃ u, F e u ∧ p u) ∧ ¬∃ e, ∀ u, F e u → p u
theorem split_neg (F : Rel A) (p : A → Prop) :
    Split F (fun u => ¬p u) ↔ Split F p := by
  simp [Split,Classical.not_forall,and_comm]

inductive Tag where
  | root | star | edge | hEdge | extra | vertex | copy | delay | dead | out
  deriving DecidableEq,Repr
inductive Stage where
  | idle | start | branch | mid (k : Kind) | last
  deriving DecidableEq,Repr
open Tag Stage
abbrev State (A : Type) := Tag × A
def steps (k : Kind) := [start,branch,mid k,last]
def step (F : Rel A) : Stage → Rel (State A)
  | idle, z, z' => z'=z
  | start, (_,a), (t,b) => (t=star ∧ b=a) ∨ t=edge
  | branch, (star,a), (t,b) => t=hEdge ∨ (t=extra ∧ b=a)
  | branch, (edge,a), (t,b) => t=vertex ∧ F a b
  | mid .second, (hEdge,a), (t,b) => t=delay ∧ b=a
  | mid _, (hEdge,a), (t,b) => t=copy ∧ F a b
  | mid k, (extra,a), (t,b) => k≠.second ∧ t=dead ∧ b=a
  | mid k, (vertex,a), (t,b) => (t=copy ∧ b=a) ∨ (k=.third ∧ t=dead ∧ b=a)
  | last, (copy,a), (t,b) => t=out ∧ b=a
  | last, (delay,a), (t,b) => t=out ∧ F a b
  | _, _, _ => False

@[local simp] theorem pullTag (t : Tag) (p : Tag → A → Prop) :
    (∀ a b, a=t → p a b) ↔ ∀ b, p t b :=
  ⟨fun h b => h t b rfl,by rintro h a b rfl; exact h b⟩
@[local simp] theorem q0false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F start (root,x)) P ↔ P (star,x) ∨ (∃ y, P (edge,y)) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q0true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F start (root,x)) P ↔ P (star,x) ∧ (∀ y, P (edge,y)) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q1false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F branch (star,x)) P ↔ (∃ y, P (hEdge,y)) ∨ P (extra,x) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q1true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F branch (star,x)) P ↔ (∀ y, P (hEdge,y)) ∧ P (extra,x) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q2false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F branch (edge,x)) P ↔ ∃ y, F x y ∧ P (vertex,y) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q2true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F branch (edge,x)) P ↔ ∀ y, F x y → P (vertex,y) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q3false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F (mid .first) (hEdge,x)) P ↔ ∃ y, F x y ∧ P (copy,y) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q3true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F (mid .first) (hEdge,x)) P ↔ ∀ y, F x y → P (copy,y) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q4false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F (mid .first) (extra,x)) P ↔ P (dead,x) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q4true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F (mid .first) (extra,x)) P ↔ P (dead,x) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q5false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F (mid .first) (vertex,x)) P ↔ P (copy,x) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q5true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F (mid .first) (vertex,x)) P ↔ P (copy,x) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q6false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F (mid .second) (hEdge,x)) P ↔ P (delay,x) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q6true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F (mid .second) (hEdge,x)) P ↔ P (delay,x) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q7false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F (mid .second) (extra,x)) P ↔ False := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q7true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F (mid .second) (extra,x)) P ↔ True := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q8false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F (mid .second) (vertex,x)) P ↔ P (copy,x) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q8true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F (mid .second) (vertex,x)) P ↔ P (copy,x) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q9false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F (mid .third) (hEdge,x)) P ↔ ∃ y, F x y ∧ P (copy,y) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q9true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F (mid .third) (hEdge,x)) P ↔ ∀ y, F x y → P (copy,y) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q10false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F (mid .third) (extra,x)) P ↔ P (dead,x) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q10true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F (mid .third) (extra,x)) P ↔ P (dead,x) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q11false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F (mid .third) (vertex,x)) P ↔ P (copy,x) ∨ P (dead,x) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q11true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F (mid .third) (vertex,x)) P ↔ P (copy,x) ∧ P (dead,x) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q12false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F last (copy,x)) P ↔ P (out,x) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q12true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F last (copy,x)) P ↔ P (out,x) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q13false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F last (delay,x)) P ↔ ∃ y, F x y ∧ P (out,y) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q13true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F last (delay,x)) P ↔ ∀ y, F x y → P (out,y) := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q14false (F : Rel A) (x : A) (P : State A → Prop) :
    quant false (step F last (dead,x)) P ↔ False := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
@[local simp] theorem q14true (F : Rel A) (x : A) (P : State A → Prop) :
    quant true (step F last (dead,x)) P ↔ True := by
  simp [quant,step,Prod.exists,Prod.forall,and_imp,or_imp,or_and_right,exists_or,forall_and,and_assoc,exists_and_left]
theorem reduction (F : Rel A) (o : A) (k : Kind) (P : State A → Prop) :
    Fits (step F) (steps k) (base k) (root,o) P ↔ Split F (fun u => P (out,u)) := by
  cases k <;> simp [Fits,steps,base,play,mode,Split,-not_exists]
  all_goals exact fun h x hx => (h ⟨x,hx⟩).elim

theorem hard_reduction (w : Word) (h : Hard w) :
    ∃ ls : List Stage, ls.length = w.length ∧
    ∀ (A : Type) (F : Rel A) (o : A) (P : State A → Prop),
      Fits (step F) ls w (root,o) P ↔ Split F (fun u => P (out,u)) := by
  obtain ⟨k,d,hw⟩ := (coverage w).mp h
  obtain ⟨ls,hp⟩ := pad idle (steps k) hw (by cases k <;> cases d <;> rfl)
  refine ⟨ls,hp.sizes.1,fun A F o P => ?_⟩
  rw [hp.gap_eq (step F) (by intros; rfl)]
  cases d
  · exact reduction F o k P
  · change Fits _ _ ((base k).map flip) _ _ ↔ _
    rw [fits_dual,reduction]
    exact split_neg F (fun u => P (out,u))

theorem split_reduction (w : Word) (h : Hard w) :
    ∃ ls : List Stage, ls.length = w.length ∧
    ∀ (A : Type) (F : Rel A) (o : A),
      (∃ P, Fits (step F) ls w (root,o) P) ↔ ∃ p, Split F p := by
  obtain ⟨ls,n,u⟩ := hard_reduction w h
  refine ⟨ls,n,fun A F o => ⟨?_,?_⟩⟩
  · rintro ⟨P,g⟩; exact ⟨_,(u A F o P).mp g⟩
  · rintro ⟨p,g⟩; exact ⟨fun z => p z.2,(u A F o _).mpr g⟩
end QP
