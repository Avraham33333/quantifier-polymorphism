import Paper.WordBounds

/- Execute the actual ROM on explicit heaps. Each check reads the final
bit and all output pointers. The reference is QP.solve, which has no clock.
The tests are supplementary to the proof for arbitrary trees. -/
namespace TrialRAM
open QP QP.RAM QP.Role
set_option autoImplicit false

def matchesAt (m : Heap Nat) (a : Slot Nat) : Val Nat → Bool
  | .pair x y =>
    match a with
    | .ptr i => i+1 < m.next && matchesAt m (m.read i) x && matchesAt m (m.read (i+1)) y
    | _ => false
  | .data (.label x) => match a with | .data (.label y) => x == y | _ => false
  | .data (.tag (.bit x)) => match a with | .data (.tag (.bit y)) => x == y | _ => false
  | .data (.tag .nil) => match a with | .data (.tag .nil) => true | _ => false
  | _ => false

def clock (rom : ROM) : Nat → State Nat → Nat → Nat × State Nat
  | 0, s, i => (i,s)
  | fuel+1, s, i =>
    if s.code.isEmpty then (i,s) else clock rom fuel (tick rom s) (i+1)

def trial (w : Word) (r : Nat) (t : Tree Nat) : IO Nat := do
  let x := loadInput w r t
  let n := w.length+nodes w t+edges w t
  let ticks := (Cost.algorithm w r t).ticks
  let (i,s) := clock (code program) (3960*n) (start program .boot x.1 x.2) 0
  unless s.code.isEmpty && s.temp.isEmpty && ticks ≤ 12*n && i ≤ 330*ticks &&
      x.1.next == 2*n+4 && s.mem.next ≤ x.1.next+i &&
      matchesAt s.mem s.root (output (solve w r t)) do
    throw <| IO.userError s!"Mismatch on {repr w}, cutoff {r}, N={n}, clock={i}."
  return i

def forests : Nat → List (List (Tree Nat))
  | 0 => [[]]
  | n+1 =>
    let options := fun a => [] :: (forests n).map (fun ts => [Tree.node a ts])
    (options 0).flatMap (fun xs => (options 1).map (fun ys => xs ++ ys))

def wordsOf : Nat → List Word
  | 0 => [[]]
  | n+1 => [U,E,C].flatMap (fun c => (wordsOf n).map (c::·))

def mainCheck : IO Unit := do
  let mut count := 0
  let mut slowest := 0
  for n in [0,1,2,3] do
    for ts in forests n do
      for w in wordsOf n do
        for r in [:n+1] do
          let j ← trial w r (.node 2 ts)
          slowest := max slowest j
          count := count+1
  unless count == 73708 do throw <| IO.userError "Unexpected test count"
  let dead := fun a => Tree.node a []
  let fan := Tree.node 2 [dead 0,dead 1]
  let root := Tree.node 2 [.node 0 fan.kids,.node 1 fan.kids]
  let wide := Tree.node 4 ((List.range 4).map dead)
  let deep := Tree.node 2 [.node 0 [fan,dead 1], .node 1 [dead 0,.node 1 [dead 7]]]
  for (w,t) in [([E,U,C],root),([C,E],wide),([E,U,E,C],deep)] do
    for r in [:w.length+1] do
      let j ← trial w r t
      slowest := max slowest j
      count := count+1
  IO.println s!"{count} word machine executions passed. Longest observed run: {slowest} instructions."
end TrialRAM
def main : IO Unit := TrialRAM.mainCheck
