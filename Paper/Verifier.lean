import Paper.Uniform
/- A common class for membership and hardness. On input x a uniform
polynomial program emits a list of clauses on named certificate bits.
A verifier reads their conjunction. We prove separately that all the
clocked tape languages have this form, and that *each* such verifier
has a deterministic polynomial checker with a bounded binary witness. -/
namespace BitModel
open QP QP.Role Fast
set_option autoImplicit false

def Uniform (L : Lang) :=
  ∃ make : Bits → CNF, Fast make ∧ ∀ x, L x ↔ Sat (make x)
theorem from_machine (L : Lang) (h : Tape.Recognizes L) : Uniform L := by
  obtain ⟨m,p,b,e⟩ := h
  exact ⟨_,Tape.tableau_fast m b,fun x => (e x).trans (Tape.cook _ _ _)⟩

def verify (f : CNF) (s : Bits) :=
  f.all (fun c => c.any (fun u => decide ((fields s).any (fun y => decide (y=u.1)) = u.2)))
theorem verify_iff (f : CNF) (s : Bits) :
    verify f s=true ↔ models (fun x => decide (x ∈ fields s)) f := by
  have e (x : Bits) : (fields s).any (fun y => decide (y=x)) = decide (x∈fields s) := by
    apply Bool.eq_iff_iff.mpr;simp
  simp [verify,models,satC,e]
theorem verify_fast : Fast (fun z : CNF × Bits => verify z.1 z.2) := by
  unfold verify
  apply Fast.all input.fst
  apply Fast.any input.snd
  apply Fast.eq _ input.snd.snd
  apply Fast.any input.fst.fst.snd.splitBits
  exact input.snd.eq input.fst.snd.fst

theorem bounded_witness (f : CNF) : Sat f ↔
    ∃ s : Bits, s.length ≤ sizeOf (vertices f) ∧ verify f s=true := by
  constructor
  · rintro ⟨p,h⟩
    refine ⟨pack ((vertices f).filter p),Nat.le_trans (pack_bound _) (filter_bound _ _),?_⟩
    rw [verify_iff,unpack]
    intro c i
    obtain ⟨⟨x,b⟩,j,e⟩ := h c i
    have u : x∈vertices f := .tail _ (List.mem_map.mpr
      ⟨(x,b),List.mem_flatten.mpr ⟨_,i,j⟩,rfl⟩)
    refine ⟨(x,b),j,?_⟩
    change p x=b at e
    simp [u,e]
  · rintro ⟨s,_,e⟩
    exact ⟨_,(verify_iff _ _).mp e⟩

theorem to_certificates {L : Lang} (g : Uniform L) : Certificates L := by
  obtain ⟨f,h,k⟩ := g
  have v : Fast vertices := (const []).push (input.join.liftMap input.fst)
  obtain ⟨_,_,p,_,b,z⟩ := v.comp h
  refine ⟨_,_,verify_fast.comp ((h.comp input.fst).pair input.snd),
    b.sub (.add (.num 1) (.mul (.num 2) .var)),fun x => ?_⟩
  rw [k]
  constructor
  · intro a
    obtain ⟨s,j,i⟩ := (bounded_witness _).mp a
    have m := (z x).2
    rw [bit_length] at m
    exact ⟨s,Nat.le_trans j m,i⟩
  · rintro ⟨s,_,e⟩;exact ⟨_,(verify_iff _ _).mp e⟩

def splitFormula (f : Family) : CNF :=
  f.flatMap (fun e => [e.map (fun x => (x,true)), e.map (fun x => (x,false))])
theorem split_formula (f : Family) : Sat (splitFormula f) ↔ ∃ p, Gadget.Splits f p := by
  unfold Sat
  apply exists_congr
  intro p
  rw [split_colors,splitFormula,models_bind]
  apply forall_congr';intro e;apply forall_congr';intro _
  have bits (b : Bool) : satC p (e.map (fun x => (x,b))) ↔ ∃ x∈e,p x=b := by
    constructor
    · rintro ⟨z,k,g⟩;obtain ⟨a,i,rfl⟩ := List.mem_map.mp k;exact ⟨a,i,g⟩
    · rintro ⟨x,i,k⟩;exact ⟨_,List.mem_map_of_mem i,k⟩
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies, forall_const, and_true,bits]
  exact ⟨fun ⟨a,b⟩ t => by cases t;exact b;exact a,fun h => ⟨h true,h false⟩⟩
theorem split_upper : Uniform splitLang := by
  have f : Fast splitFormula := by
    unfold splitFormula
    apply Fast.bind input
    exact (input.snd.liftMap (input.pair (const true))).push
      (input.snd.liftMap (input.pair (const false))).one
  exact ⟨_,f.comp normalize_fast,fun x => ((normal x).2).symm.trans (split_formula _).symm⟩

theorem split_complete : Uniform splitLang ∧ ∀ L, Uniform L → Karp L splitLang :=
  ⟨split_upper,by rintro L ⟨f,h,e⟩;exact compile_clauses h e⟩

-- Generate a certificate checker for a separating assignment. A gate
-- asserts that the side b has value b at a subtree. An asserted gate
-- requires every child, or at least one child, according to its role.
-- The two sides share the same input bit for each final identifier.
def letter : Role → Bits | U => [] | E => [false] | C => [true]
def tag (w : Word) := pack (w.map letter)
theorem tag_inj {w z : Word} : tag w=tag z ↔ w=z := by
  have e (a b : Role) : letter a=letter b ↔ a=b := by cases a <;> cases b <;> simp [letter]
  rw [tag,tag,pack_inj]
  induction w generalizing z with
  | nil => cases z <;> simp
  | cons a w ih => cases z <;> simp [e,ih]
def wire (w : Word) (b : Bool) (t : BT) :=
  true::b::pack [tag w,write w t]
theorem wire_inj {w z : Word} {b d : Bool} {t u : BT} (h : Proper w t) (k : Proper z u) :
    wire w b t=wire z d u ↔ b=d ∧ w=z ∧ t=u := by
  simp only [wire,List.cons.injEq,pack_inj,tag_inj,true_and,and_true]
  constructor
  · rintro ⟨rfl,rfl,e⟩
    exact ⟨rfl,rfl,by simpa only [roundtrip h,roundtrip k] using congrArg (parse w) e⟩
  · rintro ⟨rfl,rfl,rfl⟩;exact ⟨rfl,rfl,rfl⟩
def gate (c : Role) (w : Word) (b : Bool) (t : BT) : CNF :=
  if mode b c=b then
    t.kids.map (fun u => [(wire (c::w) b t,false),(wire w b u,true)])
  else [(wire (c::w) b t,false)::t.kids.map (fun u => (wire w b u,true))]
def circuit (b : Bool) : Word → BT → CNF
  | [],t => [[(wire [] b t,false),(false::t.val,b)]]
  | c::w,t => gate c w b t ++ t.kids.flatMap (circuit b w)
def assertBoth (w : Word) (t : BT) : CNF :=
  [[(wire w true t,true)],[(wire w false t,true)]] ++ circuit true w t ++ circuit false w t

theorem gate_iff (p : Bits → Bool) (c : Role) (w : Word) (b : Bool) (t : BT) :
    models p (gate c w b t) ↔ (p (wire (c::w) b t)=true →
      if mode b c=b then ∀ u∈t.kids,p (wire w b u)=true
      else ∃ u∈t.kids,p (wire w b u)=true) := by
  rw [gate]; split
  · simp [models];grind
  · rw [models_single,sat_cons]
    have e : satC p (t.kids.map (fun u => (wire w b u,true))) ↔
        ∃ u∈t.kids,p (wire w b u)=true := by
      constructor
      · rintro ⟨z,j,k⟩;obtain ⟨u,i,rfl⟩ := List.mem_map.mp j;exact ⟨u,i,k⟩
      · rintro ⟨u,i,k⟩;exact ⟨_,List.mem_map_of_mem i,k⟩
    rw [e];grind

theorem circuit_sound (p : Bits → Bool) (b : Bool) (w : Word) (t : BT)
    (h : models p (circuit b w t)) (k : p (wire w b t)=true) :
    test w b t (fun x => p (false::x))=b := by
  induction w generalizing t with
  | nil => simpa [circuit,k,test] using h
  | cons c w ih =>
    rw [circuit,models_append,gate_iff,models_bind] at h
    rw [test_side]
    have e := h.1 k
    split at * <;> grind

open Classical in
noncomputable def assignment (v : Bits → Bool) : Bits → Bool
  | [] => false
  | false::x => v x
  | true::l => decide (∃ w b t, Proper w t ∧ wire w b t=true::l ∧ test w b t v=b)
theorem assignment_eq (v : Bits → Bool) (w : Word) (b : Bool) (t : BT) (h : Proper w t) :
    assignment v (wire w b t)=true ↔ test w b t v=b := by
  classical
  unfold wire
  rw [assignment,decide_eq_true_eq]
  constructor
  · rintro ⟨z,d,u,k,e,g⟩
    obtain ⟨rfl,rfl,rfl⟩ := (wire_inj k h).mp e
    exact g
  · exact fun q => ⟨_,_,_,h,rfl,q⟩

theorem circuit_complete (v : Bits → Bool) (b : Bool) (w : Word) (t : BT) (h : Proper w t) :
    models (assignment v) (circuit b w t) := by
  induction w generalizing t with
  | nil =>
    simp only [circuit,models_single,sat_cons,sat_empty,or_false]
    by_cases k : assignment v (wire [] b t)=true
    · exact .inr ((assignment_eq _ _ _ _ h).mp k)
    · exact .inl (Bool.eq_false_iff.mpr k)
  | cons c w ih =>
    rw [circuit,models_append,models_bind,gate_iff,assignment_eq _ _ _ _ h,test_side]
    rw [Proper] at h
    refine ⟨?_,fun y i => ih y (h.2 y i)⟩
    split
    · exact fun u z i => (assignment_eq _ _ _ _ (h.2 z i)).mpr (u z i)
    · rintro ⟨z,i,e⟩;exact ⟨z,i,(assignment_eq _ _ _ _ (h.2 z i)).mpr e⟩

theorem both_iff (w : Word) (t : BT) (h : Proper w t) :
    Sat (assertBoth w t) ↔ Bad w t := by
  have e (p) : models p (assertBoth w t) ↔
      ((p (wire w true t)=true ∧ p (wire w false t)=true) ∧ models p (circuit true w t)) ∧
      models p (circuit false w t) := by
    simp only [assertBoth,models_append,sat_cons,sat_empty,or_false,show ∀ a b, models p [a,b] ↔ satC p a ∧ satC p b by
      intros;simp [models]]
  constructor
  · rintro ⟨p,g⟩
    obtain ⟨⟨⟨a,b⟩,u⟩,v⟩ := (e p).mp g
    exact ⟨_,(sep_side _ _ _ true).mpr ⟨circuit_sound _ _ _ _ u a,circuit_sound _ _ _ _ v b⟩⟩
  · rintro ⟨v,g⟩
    rw [sep_side _ _ _ true] at g
    exact ⟨_,(e _).mpr ⟨⟨⟨(assignment_eq v _ _ _ h).mpr g.1,(assignment_eq v _ _ _ h).mpr g.2⟩,
      circuit_complete _ _ _ _ h⟩,circuit_complete _ _ _ _ h⟩⟩


theorem wire_fast (w : Word) (b : Bool) : Fast (wire w b) :=
  (const true).push ((const b).push ((const (tag w)).push (write_fast w).one).encode)
theorem gate_fast (c : Role) (w : Word) (b : Bool) : Fast (gate c w b) := by
  have r := (wire_fast (c::w) b).pair (const false)
  have s := (wire_fast w b).pair (const true)
  by_cases h : mode b c=b
  · unfold gate;simp only [ite_eq_left h]
    apply Fast.map input.kids
    exact (r.comp input.fst).push (s.comp input.snd).one
  · unfold gate;simp only [ite_eq_right h]
    exact (r.push (input.kids.liftMap s)).one
theorem circuit_fast (b : Bool) (w : Word) : Fast (circuit b w) := by
  induction w with
  | nil =>
    exact (((wire_fast [] b).pair (const false)).push
      (((const false).push input.val).pair (const b)).one).one
  | cons c w ih =>
    change Fast (fun t => gate c w b t ++ t.kids.flatMap (circuit b w))
    apply Fast.cat (gate_fast c w b)
    apply Fast.bind input.kids
    exact ih.comp input.snd
theorem both_fast (w : Word) : Fast (assertBoth w) :=
  (((((wire_fast w true).pair (const true)).one).push
    ((wire_fast w false).pair (const true)).one.one).cat (circuit_fast true w)).cat (circuit_fast false w)
theorem uniform_upper (w : Word) : Uniform (negate (accepts w)) := by
  refine ⟨_,(checked_fast w).branch ((both_fast w).comp (parse_fast w)) (const []),fun x => ?_⟩
  rw [negate,meaning]
  by_cases h : checked w x=true
  · rw [ite_eq_left h,both_iff]
    · simp [h]
    · exact (legal_iff _ _).mp ((Bool.and_eq_true _ _).mp h).2
  · rw [ite_eq_right h]
    exact iff_of_true (fun k => h k.1) ⟨fun _ => false,fun _ i => by cases i⟩
end BitModel
