import QuantifierPolymorphism.Sizes

/- A straight-line representation. A stage has four constant-target ports,
one test port and one witness port. Each wire is a fixed-size slot in
this stage or the immediately following stage. Its cost is independent
of the number of uses of its source. Decoding is specification only. -/
namespace Sharing
open QP Role
set_option autoImplicit false

abbrev Four := Bool → Bool → Test
structure Bundle where
  ports : Four
  test : Test
  witness : QP.Open

-- Each constant-target output is a literal or a single bounded quantifier.
inductive Head where
  | lit (k : Bool)
  | bind (u side k : Bool)

def Head.expand (old : Four) : Head → Test
  | .lit k => .lit k
  | .bind u b k => .bind u (old b k)

-- A test can read any of the four current outputs and the next test.
inductive Gate where
  | here (side k : Bool)
  | later
  | neg (p : Gate)
  | both (p q : Gate)
  | either (p q : Gate)
  | bind (u : Bool) (p : Gate)

def Gate.expand (now : Four) (d : Test) : Gate → Test
  | .here b k => now b k
  | .later => d
  | .neg p => .neg (expand now d p)
  | .both p q => .both (expand now d p) (expand now d q)
  | .either p q => .either (expand now d p) (expand now d q)
  | .bind u p => .bind u (expand now d p)

inductive Output where
  | test (p : Gate)
  | later
  | both (p q : Output)
  | imp (p q : Output)
  | next (p : Output)

def Output.expand (now : Four) (old : Bundle) : Output → QP.Open
  | .test p => .test (p.expand now old.test)
  | .later => old.witness
  | .both p q => .both (expand now old p) (expand now old q)
  | .imp p q => .imp (expand now old p) (expand now old q)
  | .next p => .next (expand now old p)

structure Stage where
  cells : Bool → Bool → Head
  decision : Gate
  marker : Output

def Stage.expand (s : Stage) (old : Bundle) : Bundle :=
  let now := fun b k => (s.cells b k).expand old.ports
  ⟨now,s.decision.expand now old.test,s.marker.expand now old⟩

def blank : Bundle := ⟨fun _ _ => .lit false,.lit false,.test (.lit false)⟩
def unfoldProgram : List Stage → Bundle
  | [] => blank
  | s::ss => s.expand (unfoldProgram ss)

def agrees (k : Bool) : Gate := .both (.here true k) (.neg (.here false k))
def stop (f : Bool → Bool → Head) : Stage :=
  ⟨f,.either (agrees true) (agrees false),.test (agrees true)⟩
def step (c : Role) (r : Nat) : Stage :=
  let f := fun b k => Head.bind (mode b c) b k
  if r=0 then stop f else
  match c with
  | U => ⟨f,.both (.here true true) (.bind false .later),.next (.imp (.test .later) .later)⟩
  | E => ⟨f,.both (.neg (.here false false)) (.bind false .later),.next (.both (.test .later) .later)⟩
  | C => ⟨f,.bind true .later,.next .later⟩

def compile : Word → Nat → List Stage
  | [], _ => [stop (fun _ k => .lit k)]
  | c::w, r => step c r :: compile w (r-1)

theorem exact_syntax (w : Word) (r : Nat) (h : r ≤ w.length) :
    unfoldProgram (compile w r) = ⟨fun b k => closed b k w,D w r,W w r⟩ := by
  induction w generalizing r with
  | nil =>
    have : r = 0 := by simpa using h
    subst r; rfl
  | cons c w ih =>
    rw [compile,unfoldProgram,ih _ (by simp at h; omega)]
    cases r <;> cases c <;> rfl

-- One unit per constructor or slot reference. A binder pays for the
-- entire guard, even if the same guard was already stored in this stage.
def Head.space (g : Nat) : Head → Nat
  | .lit _ => 1
  | .bind _ _ _ => 2+g
def Gate.space (g : Nat) : Gate → Nat
  | .here _ _ | .later => 1
  | .neg p => 1 + space g p
  | .both p q | .either p q => 1 + space g p + space g q
  | .bind _ p => 1 + g + space g p
def Output.space (g : Nat) : Output → Nat
  | .test p => 1 + p.space g
  | .later => 1
  | .both p q | .imp p q => 1 + space g p + space g q
  | .next p => 1 + space g p
def Stage.space (s : Stage) (g : Nat) :=
  1 + (s.cells true true).space g + (s.cells true false).space g +
  (s.cells false true).space g + (s.cells false false).space g +
  s.decision.space g + s.marker.space g
def space (cost : Nat → Nat) : List Stage → Nat → Nat
  | [], _ => 0
  | s::ss, i => s.space (cost i) + space cost ss (i+1)

theorem stage_bound (a : Role) (r g : Nat) : (step a r).space g ≤ 23+5*g := by
  cases r <;> cases a <;>
    simp [step,stop,agrees,Stage.space,Head.space,Gate.space,Output.space] <;> omega

theorem space_bound (w : Word) (r : Nat) (cost : Nat → Nat) (i : Nat) :
    space cost (compile w r) i ≤ 23 * weight cost w i := by
  induction w generalizing r i with
  | nil => simp [compile,space,weight,stop,agrees,Stage.space,Head.space,Gate.space,Output.space]
  | cons c w ih =>
    rw [compile,space,weight]
    have := stage_bound c r (cost i)
    have := ih (r-1) (i+1)
    omega

theorem shared_formulas (w : Word) (r : Nat) (hr : r ≤ w.length) (cost : Nat → Nat) :
    ∃ program : List Stage, space cost program 0 ≤ 23 * weight cost w 0 ∧
    (unfoldProgram program).test = D w r ∧ (unfoldProgram program).witness = W w r ∧
    ∀ b k, (unfoldProgram program).ports b k = closed b k w := by
  refine ⟨compile w r,space_bound _ _ _ _,?_⟩
  rw [exact_syntax _ _ hr]
  exact ⟨rfl,rfl,fun _ _ => rfl⟩
end Sharing
