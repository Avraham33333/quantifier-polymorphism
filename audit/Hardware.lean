import Paper.Simulation

/- Execute the two-input framing routine on the compiled three-tape machine.
Compare its initial configuration, head movement, halting step and final
output against the string specification. -/
namespace TapeTest
open Physical BitModel ClassicalTM
set_option autoImplicit false

def program := prependPair (.seq (spit (fun b => [true,b])) (.seq (addA (some false)) ca))
def M := hardware (control program)
def start (x y : Bits) : M.Config :=
  (M.beginQ,fun i => ⟨0, Machine.value (match (i : Port) with
    | none => x | some false => y | some true => [])⟩)
example (x y : Bits) : start x y = M.initial x y := by
  unfold start Machine.initial
  congr 1
  funext i
  change Port at i
  rcases i with (_|(_|_)) <;>
    unfold Machine.inputAt <;> simp [M,hardware]
  funext j
  simp [Machine.value]

/- Materialize the three updated tapes once per step. Otherwise the
   interpreter repeatedly evaluates the same function-valued projections. -/
@[noinline] def packTapes (a b c : ClassicalTM.Tape Sym) : M.Data :=
  select ⟨a,b,c⟩
def snap (d : M.Config) : M.Config :=
  (d.1,packTapes (d.2 none) (d.2 (some false)) (d.2 (some true)))
def execute (s : M.Config) : Nat → M.Config
  | 0 => s
  | n+1 => snap (M.step (execute s n))
example (s : M.Config) (n : Nat) : execute s n = M.run s n := by
  have freeze (d : M.Config) : snap d = d := by
    apply Prod.ext
    · rfl
    funext i
    change Port at i
    rcases i with (_|(_|_)) <;> rfl
  induction n with
  | zero => rfl
  | succ n ih => rw [execute,freeze,ih,Machine.run]

def trial (x y : Bits) : Bool := Id.run do
  let deadline := 2*(18*x.length+2*y.length+12)
  let expected := quoteBits x ++ y.reverse
  let before := execute (start x y) (deadline-1)
  let c := M.step before
  let t := c.2 M.main
  return !M.halt before.1 && M.halt c.1 &&
    t.pos == (x.length : Int)-(expected.length : Int) &&
    (List.range (expected.length+1)).all (fun n =>
       @BEq.beq (Option Bool) _ (t.atCell (t.pos + n)) expected[n]?)

def strings : Nat → List Bits
  | 0 => [[]]
  | n+1 => let s := strings n
           [] :: (s.map (false::·) ++ s.map (true::·))

def test : IO Unit := do
  let cases := strings 5
  for x in cases do
    for y in cases do
      unless trial x y do throw <| IO.userError s!"Machine disagreed at {x} and {y}"
  IO.println s!"Passed {cases.length * cases.length} two-input runs on three tapes. Checked halting time, head position, all output bits and the terminating blank."
end TapeTest
#eval TapeTest.test
