import Paper.Clauses

/- Cook-style reduction on bit strings. A one-tape nondeterministic
   machine has a finite list of rules. Each computation chooses a rule
   at each step. The tape is unbounded on the right, and a left move
   at position zero stays there. No fixed bound on the alphabet is needed.
   Codes 0,1,2 mean blank, input zero and input one. State 0 starts,
   state 1 accepts. We use a positive polynomial clock and acceptance
   at the last step (an accepting sink can idle). -/
namespace BitModel.Tape
open QP Fast
set_option autoImplicit false
abbrev Rule := Nat × Nat × Nat × Nat × Bool
abbrev Machine := List Rule
abbrev Act := Nat × Nat
def instr (m : Machine) (a : Act) := m.getD a.2 (0,0,0,0,false)
def src (m : Machine) (a : Act) := (instr m a).1
def readSym (m : Machine) (a : Act) := (instr m a).2.1
def dst (m : Machine) (a : Act) := (instr m a).2.2.1
def ink (m : Machine) (a : Act) := (instr m a).2.2.2.1
def headNext (m : Machine) (a : Act) :=
  if (instr m a).2.2.2.2 then a.1+1 else a.1-1
def initial (x : Bits) (i : Nat) := (x.map (fun b => if b then 2 else 1)).getD i 0
def contents (m : Machine) (x : Bits) (a : Nat → Act) : Nat → Nat → Nat
  | 0,i => initial x i
  | t+1,i => if i=(a t).1 then ink m (a t) else contents m x a t i

-- The unbounded time-indexed semantics mentions neither a finite
-- tableau nor a certificate. Only a finite initial segment is inspected.
def Run (m : Machine) (x : Bits) (T : Nat) (a : Nat → Act) : Prop :=
  ∀ t, t<T →
    (a t).2 < m.length ∧
    (t=0 → (a t).1=0 ∧ src m (a t)=0) ∧
    (t+1=T → dst m (a t)=1) ∧
    (t+1<T → (a (t+1)).1=headNext m (a t) ∧ src m (a (t+1))=dst m (a t)) ∧
    readSym m (a t) = contents m x a t (a t).1

def Recognizes (L : Lang) := ∃ (m : Machine) (p : Nat → Nat), Bound p ∧
    ∀ x, L x ↔ ∃ a, Run m x (p x.length+1) a
theorem head_bound {m x T a} (h : Run m x T a) (t : Nat) (u : t<T) : (a t).1 ≤ t := by
  induction t with
  | zero => exact Nat.le_of_eq ((h _ u).2.1 rfl).1
  | succ t ih =>
    have e : t<T := by omega
    rw [((h t e).2.2.2.1 u).1,headNext]
    have := ih e
    split <;> omega

def unary (n : Nat) := (List.range n).map (fun _ => true)
theorem unary_inj {i j : Nat} : unary i=unary j ↔ i=j := by
  exact ⟨fun h => by simpa [unary] using congrArg List.length h,congrArg _⟩
def key (b : Bool) (t i j : Nat) := b::pack [unary t,unary i,unary j]
def takeKey (t : Nat) (a : Act) := key true t a.1 a.2
def cell := key false
theorem keys (b c : Bool) (t i j u v w : Nat) :
    key b t i j = key c u v w ↔ b=c ∧ t=u ∧ i=v ∧ j=w := by
  simp [key,pack_inj,unary_inj]
def options (m : Machine) (T : Nat) :=
  (List.range T).flatMap (fun i => (List.range m.length).map (fun j => (i,j)))
theorem options_iff (m : Machine) (T : Nat) (a : Act) :
    a∈options m T ↔ a.1<T ∧ a.2<m.length := by cases a; simp [options]
def alphabet (m : Machine) := [0,1,2] ++ m.map (fun d => d.2.2.2.1)
theorem ink_in (m : Machine) (a : Act) (h : a.2<m.length) : ink m a ∈ alphabet m := by
  unfold ink instr
  simp only [List.getD,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨_,List.getElem_mem h,rfl⟩)
theorem initial_in (m : Machine) (x : Bits) (i : Nat) : initial x i ∈ alphabet m := by
  apply List.mem_append_left
  unfold initial List.getD
  cases h : (x.map _)[i]? with
  | none => simp
  | some d =>
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    cases b <;> simp

def only (b : Bool) (c : Clause) : CNF := if b then [c] else []
def permit (m : Machine) (T t : Nat) (a : Act) :=
  (!(decide (t=0)) || (decide (a.1=0) && decide (src m a=0))) &&
    (!(decide (t+1=T)) || decide (dst m a=1))
def follows (m : Machine) (a b : Act) :=
  decide (b.1=headNext m a) && decide (src m b=dst m a)

def update (m : Machine) (t : Nat) (a : Act) (i s : Nat) : CNF :=
  only (decide (i=a.1) && !(decide (s=readSym m a)))
    [(takeKey t a,false),(cell t i s,false)] ++
  [[(takeKey t a,false),(cell t i s,false),
      (cell (t+1) i (if decide (i=a.1) then ink m a else s),true)]]

def requirements (m : Machine) (T t : Nat) (a : Act) : CNF :=
  only (!(permit m T t a)) [(takeKey t a,false)] ++
  (options m T).flatMap (fun b =>
    only (!(decide (t+1=T)) && !(follows m a b)) [(takeKey t a,false),(takeKey (t+1) b,false)]) ++
  (List.range T).flatMap (fun i => (alphabet m).flatMap (update m t a i))

def tableau (m : Machine) (x : Bits) (T : Nat) : CNF :=
  (List.range T).flatMap (fun i => [[(cell 0 i (initial x i),true)]]) ++
  (List.range T).flatMap (fun t =>
    [(options m T).map (fun a => (takeKey t a,true))] ++
    (options m T).flatMap (requirements m T t))

theorem only_iff (v : Bits → Bool) (b : Bool) (c : Clause) :
    models v (only b c) ↔ (b=true → satC v c) := by
  cases b <;> simp [only,models]
theorem update_iff (v : Bits → Bool) (m : Machine) (t : Nat) (a : Act) (i s : Nat) :
    models v (update m t a i s) ↔ (v (takeKey t a)=true → v (cell t i s)=true →
      (i=a.1 → s=readSym m a) ∧
      v (cell (t+1) i (if i=a.1 then ink m a else s))=true) := by
  simp only [update,models_append,only_iff,models_single,sat_cons,sat_empty,
    Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  grind
theorem required (v : Bits → Bool) (m : Machine) (T t : Nat) (a : Act) (ht : t<T) :
    models v (requirements m T t a) ↔ (v (takeKey t a)=true →
      (t=0 → a.1=0 ∧ src m a=0) ∧ (t+1=T → dst m a=1) ∧
      (t+1<T → ∀ b∈options m T, v (takeKey (t+1) b)=true →
        b.1=headNext m a ∧ src m b=dst m a) ∧
      ∀ i, i<T → ∀ s∈alphabet m, v (cell t i s)=true →
        (i=a.1 → s=readSym m a) ∧
        v (cell (t+1) i (if i=a.1 then ink m a else s))=true) := by
  simp only [requirements,models_append,models_bind,List.mem_range,only_iff,update_iff,
    permit,follows,sat_cons,sat_empty,Bool.and_eq_true,Bool.not_eq_true',
    Bool.and_eq_false_iff,Bool.or_eq_false_iff,decide_eq_true_eq,decide_eq_false_iff_not,
    Bool.not_eq_false']
  by_cases h : v (takeKey t a)=true
  · simp [h]
    grind
  · simp [h]

theorem tableau_iff (v : Bits → Bool) (m : Machine) (x : Bits) (T : Nat) :
    models v (tableau m x T) ↔
    (∀ i, i<T → v (cell 0 i (initial x i))=true) ∧
    ∀ t, t<T → (∃ a∈options m T, v (takeKey t a)=true) ∧
                ∀ a∈options m T, models v (requirements m T t a) := by
  simp only [tableau,models_append,models_bind,List.mem_range,models_single,sat_cons,
    sat_empty,or_false]
  have e (t : Nat) : satC v ((options m T).map (fun a => (takeKey t a,true))) ↔
      ∃ a∈options m T, v (takeKey t a)=true := by
    constructor
    · rintro ⟨u,h,k⟩; obtain ⟨a,j,rfl⟩ := List.mem_map.mp h;exact ⟨a,j,k⟩
    · rintro ⟨a,j,k⟩;exact ⟨_,List.mem_map_of_mem j,k⟩
  simp only [e]

theorem decode_run (m : Machine) (x : Bits) (T : Nat) (h : Sat (tableau m x T)) :
    ∃ a, Run m x T a := by
  obtain ⟨v,g⟩ := h
  obtain ⟨init,steps⟩ := (tableau_iff _ _ _ _).mp g
  have pick (t : Nat) : ∃ a, t<T → a∈options m T ∧ v (takeKey t a)=true := by
    by_cases h : t<T
    · obtain ⟨a,i,k⟩ := (steps t h).1;exact ⟨a,fun _ => ⟨i,k⟩⟩
    · exact ⟨(0,0),fun k => (h k).elim⟩
  let a := fun t => Classical.choose (pick t)
  have chosen (t) (e : t<T) : a t∈options m T ∧ v (takeKey t (a t))=true :=
    Classical.choose_spec (pick t) e
  have active (t) (e : t<T) :=
    (required v m T t (a t) e).mp ((steps t e).2 (a t) (chosen t e).1) (chosen t e).2
  have bounds (t) (e : t<T) := (options_iff _ _ _).mp (chosen t e).1
  have live (t i) (u : t≤T) (r : i<T) :
      contents m x a t i ∈ alphabet m ∧ v (cell t i (contents m x a t i))=true := by
    induction t with
    | zero => exact ⟨initial_in _ _ _,init i r⟩
    | succ t ih =>
      obtain ⟨j,z⟩ := ih (by omega)
      have e : t<T := by omega
      rw [contents]
      refine ⟨?_,((active t e).2.2.2 i r _ j z).2⟩
      split
      · exact ink_in m _ (bounds t e).2
      · exact j
  refine ⟨a,fun t e => ⟨(bounds t e).2,(active t e).1,(active t e).2.1,?_,?_⟩⟩
  · exact fun k => (active t e).2.2.1 k _ (chosen _ k).1 (chosen _ k).2
  · have r := (bounds t e).1
    obtain ⟨j,z⟩ := live t _ (by omega) r
    exact (((active t e).2.2.2 _ r _ j z).1 rfl).symm

theorem encode_run (m : Machine) (x : Bits) (T : Nat) (a : Nat → Act) (h : Run m x T a) :
    Sat (tableau m x T) := by
  classical
  let v := fun z => decide ((∃ t, takeKey t (a t)=z) ∨
    ∃ t i, cell t i (contents m x a t i)=z)
  have st (t i s) : v (cell t i s)=true ↔ contents m x a t i=s := by
    simp [v,takeKey,cell,keys]
  have sel (t) (b : Act) : v (takeKey t b)=true ↔ a t=b := by
    simp [v,takeKey,cell,keys,Prod.ext_iff]
  refine ⟨v,(tableau_iff _ _ _ _).mpr ⟨fun i _ => (st 0 i _).mpr rfl,fun t e => ?_⟩⟩
  have j := h t e
  have opt := (options_iff m T (a t)).mpr ⟨Nat.lt_of_le_of_lt (head_bound h _ e) e,j.1⟩
  refine ⟨⟨a t,opt,(sel t _).mpr rfl⟩,fun b _ => (required _ _ _ _ _ e).mpr ?_⟩
  intro u
  rw [← (sel _ _).mp u]
  refine ⟨j.2.1,j.2.2.1,?_,?_⟩
  · intro k d _ o;rw [← (sel _ _).mp o];exact j.2.2.2.1 k
  · intro i _ s _ ss
    rw [← (st _ _ _).mp ss]
    exact ⟨by rintro rfl;exact j.2.2.2.2.symm,(st _ _ _).mpr rfl⟩

theorem cook (m : Machine) (x : Bits) (T : Nat) :
    (∃ a, Run m x T a) ↔ Sat (tableau m x T) :=
  ⟨fun ⟨_,h⟩ => encode_run _ _ _ _ h,decode_run _ _ _⟩
end BitModel.Tape
