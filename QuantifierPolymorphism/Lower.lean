import QuantifierPolymorphism.Depth
/-! Two-element obstructions, including omission of an earlier changed
coordinate. A switch forces two opposite bit patterns on the same pair. -/
namespace QP
open Role
set_option autoImplicit false
set_option grind.warning false
abbrev BS := Scope Bool
abbrev BP := Target Bool

def binaryNode (allow : Bool → Prop) (child : Bool → BS) : BS
  | [], x => allow x
  | x::p, y => child x p y

@[simp] theorem down_node (A : Bool → Prop) (B : Bool → BS) (x : Bool) :
    down (binaryNode A B) x = B x := rfl

def force (G : BS) := binaryNode (· = false) (fun _ => G)
def fork (A B : BS) := binaryNode (fun _ => True) (fun x => if x then B else A)
def stop : BS := fun _ _ => False

@[simp] theorem force_legal (G : BS) (p : List Bool) :
    Legal (force G) (false::p) ↔ Legal G p := by simp [Legal,force,binaryNode,down]
theorem force_run (G : BS) (c : Role) (w : Word) (b : Bool) (P : BP) :
    run (force G) (c::w) b P ↔ run G w b (tailP P false) := by
  rw [run_cons]
  cases h : mode b c <;> simp [quant,force,binaryNode,down]
theorem fork_run (A B : BS) (c : Role) (w : Word) (b : Bool) (P : BP) :
    run (fork A B) (c::w) b P ↔
      if mode b c then run A w b (tailP P false) ∧ run B w b (tailP P true)
      else run A w b (tailP P false) ∨ run B w b (tailP P true) := by
  rw [run_cons]
  cases h : mode b c <;> simp [quant,fork,binaryNode,down,Bool.forall_bool,Bool.exists_bool]

def line : Word → BS
  | [] => stop
  | _::w => force (line w)
def bitsPath (w : Word) := List.replicate w.length false
@[simp] theorem path_cons (c : Role) (w : Word) : bitsPath (c::w) = false::bitsPath w := by
  simp [bitsPath,List.replicate_succ]
@[simp] theorem line_legal (w : Word) : Legal (line w) (bitsPath w) := by
  induction w <;> simp_all [line,Legal,bitsPath,force,binaryNode,down,List.replicate_succ]
@[simp] theorem line_run (w : Word) (b : Bool) (P : BP) :
    run (line w) w b P ↔ P (bitsPath w) := by
  induction w generalizing P with
  | nil => exact Iff.rfl
  | cons c w ih => rw [line,force_run,ih,path_cons]; rfl

theorem deadScope (w : Word) (h : C ∈ w) :
    ∃ G : BS, ∀ b P, run G w b P ↔ b=true := by
  induction w with
  | nil => contradiction
  | cons c w ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨stop,by intro b P; cases b <;> simp [run_cons,mode,quant,stop]⟩
    · obtain ⟨G,hG⟩ := ih h
      exact ⟨force G, by intro b P; rw [force_run,hG]⟩

-- With a UC tail obtain (p,false); with EC obtain (true,p).
theorem kill (w : Word) (u : Bool)
    (h : [if u then U else E,C].Sublist w) :
    ∃ G : BS, Legal G (bitsPath w) ∧ ∀ b P, run G w b P ↔
      if b=u then P (bitsPath w) else b=true := by
  induction w with
  | nil => simp at h
  | cons c w ih =>
    rcases (sub2 ..).mp h with h|⟨rfl,hmem⟩
    · obtain ⟨G,hl,hG⟩ := ih h
      refine ⟨force G, by simp [hl], ?_⟩
      intro b P
      rw [force_run,hG,path_cons]; rfl
    · obtain ⟨G,hG⟩ := deadScope w hmem
      refine ⟨fork (line w) G, ?_, ?_⟩
      · rw [path_cons]; exact ⟨trivial, line_legal w⟩
      · intro b P; rw [fork_run,path_cons]
        cases u <;> cases b <;> simp [mode,hG,tailP]

structure Switch (w : Word) (a b : List Bool) (G H : BS) : Prop where
  different : a ≠ b
  sizeA : a.length = w.length
  sizeB : b.length = w.length
  legalG : Legal G a ∧ Legal G b
  legalH : Legal H a ∧ Legal H b
  gapG : ∀ P, Gap G w P ↔ P a ∧ ¬P b
  gapH : ∀ P, Gap H w P ↔ P b ∧ ¬P a

theorem switches (c : Role) (w : Word)
    (h : (c=E ∧ [U,C].Sublist w) ∨ (c=U ∧ [E,C].Sublist w)) :
    ∃ G H, Switch (c::w) (false::bitsPath w) (true::bitsPath w) G H := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · obtain ⟨G,hl,hG⟩ := kill w true h
    exact ⟨fork G (line w), fork (line w) G, by
      constructor
      · simp
      · simp [bitsPath]
      · simp [bitsPath]
      · exact ⟨⟨trivial,hl⟩,⟨trivial,line_legal _⟩⟩
      · exact ⟨⟨trivial,line_legal _⟩,⟨trivial,hl⟩⟩
      all_goals intro P; simp [Gap,fork_run,mode,hG,tailP]; grind⟩
  · obtain ⟨G,hl,hG⟩ := kill w false h
    exact ⟨fork (line w) G, fork G (line w), by
      constructor
      · simp
      · simp [bitsPath]
      · simp [bitsPath]
      · exact ⟨⟨trivial,line_legal _⟩,⟨trivial,hl⟩⟩
      · exact ⟨⟨trivial,hl⟩,⟨trivial,line_legal _⟩⟩
      all_goals intro P; simp [Gap,fork_run,mode,hG,tailP]; grind⟩

theorem any_switch (w : Word) (h : Triple w) : ∃ a b G H, Switch w a b G H := by
  induction w with
  | nil => simp [Triple] at h
  | cons c w ih =>
    by_cases hw : Triple w
    · obtain ⟨a,b,G,H,s⟩ := ih hw
      refine ⟨false::a,false::b,force G,force H,?_⟩
      constructor
      · simp [s.different]
      · simp [s.sizeA]
      · simp [s.sizeB]
      · simp [s.legalG.1,s.legalG.2]
      · simp [s.legalH.1,s.legalH.2]
      · intro P; simp only [Gap,force_run]; exact s.gapG _
      · intro P; simp only [Gap,force_run]; exact s.gapH _
    · refine ⟨_,_,switches c w ?_⟩
      simp only [Triple,sub3] at h hw
      grind

def Clash (w : Word) (i : Nat) :=
  ∃ G : BS, (∃ P, Gap G w P) ∧ ∀ P, Gap G w P →
    ∃ a b, a.length = w.length ∧ b.length = w.length ∧ Legal G a ∧ Legal G b ∧
      (∀ j, j ≠ i → a[j]? = b[j]?) ∧ P a ∧ ¬P b

theorem clash_zero (c : Role) (w : Word) (h : Triple (c::w)) : Clash (c::w) 0 := by
  by_cases hc : c=C
  · subst c
    have hw : Triple w := by simpa [Triple,sub3] using h
    obtain ⟨a,b,G,H,s⟩ := any_switch w hw
    have g (P : BP) : Gap (fork G H) (C::w) P ↔
        (P (false::a) ∧ ¬P (false::b)) ∧ (P (true::b) ∧ ¬P (true::a)) := by
      change _ ↔ (_ ∧ _) ∧ (_ ∧ _)
      have h₀ := s.gapG (tailP P false)
      have h₁ := s.gapH (tailP P true)
      simp [Gap,fork_run,mode,tailP] at h₀ h₁ ⊢
      grind
    refine ⟨fork G H,⟨fun p => p = false::a ∨ p = true::b, (g _).mpr ?_⟩,?_⟩
    · simp [s.different, Ne.symm s.different]
    · intro P hp
      exact ⟨false::a,true::a,by simp [s.sizeA],by simp [s.sizeA],
        ⟨trivial,s.legalG.1⟩,⟨trivial,s.legalH.1⟩,by intro j hj; cases j <;> simp_all,
        ((g _).mp hp).1.1, ((g _).mp hp).2.2⟩
  · have hh : (c=E ∧ [U,C].Sublist w) ∨ (c=U ∧ [E,C].Sublist w) := by
      have hs := (triple_iff _).mp h
      cases c <;> simp [sub2] at * <;> grind
    obtain ⟨G,H,s⟩ := switches c w hh
    refine ⟨G,⟨fun p => p = false::bitsPath w,(s.gapG _).mpr ⟨rfl,by simp⟩⟩,?_⟩
    intro P hp
    exact ⟨_,_,s.sizeA,s.sizeB,s.legalG.1,s.legalG.2,
      by intro j hj; cases j <;> simp_all, (s.gapG _).mp hp⟩

theorem clash (w : Word) (i : Nat) (hi : i < depth w) : Clash w i := by
  induction w generalizing i with
  | nil => simp [depth] at hi
  | cons c w ih =>
    cases i with
    | zero => exact clash_zero c w ((depth_pos _).mp hi)
    | succ i =>
      obtain ⟨G,⟨P,hp⟩,ob⟩ := ih i (by rw [depth] at hi; split at hi <;> omega)
      refine ⟨force G,⟨fun p => P p.tail,?_⟩,?_⟩
      · simp only [Gap,force_run]; exact hp
      · intro Q h
        simp only [Gap,force_run] at h
        obtain ⟨a,b,ha,hb,la,lb,e,t⟩ := ob (tailP Q false) h
        exact ⟨false::a,false::b,by simp [ha],by simp [hb],by simp [la],by simp [lb],
          by intro j hj; cases j with
             | zero => rfl
             | succ j => exact e j (by omega), t⟩

def Sufficient (w : Word) (I : Nat → Prop) :=
  ∀ (α : Type) [Nonempty α] (G : Scope α) (P : Target α), Gap G w P →
    ∃ Q, Gap G w Q ∧ Supported G w.length I Q

theorem least_support (w : Word) (I : Nat → Prop) :
    Sufficient w I ↔ ∀ i, i < depth w → I i := by
  constructor
  · intro h i hi
    obtain ⟨G,⟨P,g⟩,ob⟩ := clash w i hi
    obtain ⟨Q,hq,s⟩ := h Bool G P g
    obtain ⟨a,b,ha,hb,la,lb,e,t,f⟩ := ob Q hq
    exact Classical.byContradiction fun hn => f ((s a b ha hb la lb (fun j hj =>
      e j (fun eq => hn (eq ▸ hj)))).mp t)
  · intro h α _ G P g
    exact ⟨_,least_upper h g⟩
end QP
