import Lean4Lean.Replay

/- A standalone auditing executable. Start Lean4Lean with an empty environment.
   Use its own recursive declaration checker on every name in AllAxioms.lean.
   Sharing a single state allows the roots to share the checked dependencies. -/
open Lean Lean4Lean.Replay

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Paper}] {} 0
  let mut names : Array Name := #[]
  let file ← IO.FS.readFile "audit/AllAxioms.lean"
  for line in file.splitOn "\n" do
    if line.startsWith "#print axioms " then
      names := names.push (line.drop 14).toName
  unless names.size == 689 do throw <| IO.userError "Incomplete list of proof roots"
  let mut remaining : NameSet := {}
  let cs := env.constants.map₁
  for (n, ci) in cs do
    if !ci.isUnsafe && !ci.isPartial then remaining := remaining.insert n
  let ctx : Lean4Lean.Replay.Context := {newConstants := cs}
  let init : Lean4Lean.Replay.State := {remaining,env := .empty `Paper (stage₁ := false)}
  let (_,s) ← StateRefT'.run (s:=init) do
    ReaderT.run (r:=ctx) do
      for n in names do
        replayConstant n
        unless ((← get).env.constants.find? n).any (·.isTheorem) do
          throw <| IO.userError s!"Missing theorem {n}"
        IO.println s!"VERIFIED {n}"
      checkPostponedConstructors
      checkPostponedRecursors
      checkQuotInit
  IO.println s!"Checked all {names.size} roots from an empty Lean4Lean environment."
  IO.println s!"Lean4Lean added {s.numAdded} declarations. Constructors and recursors match."
