import Lean
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Paper}] {} 0
  let rootLines := (← IO.FS.readFile "audit/AllAxioms.lean").splitOn "\n"
  let mut todo : Array Name := #[]
  for line in rootLines do
    if line.startsWith "#print axioms " then
      let n := (line.drop 14).toString.toName
      unless (env.find? n).any (·.isTheorem) do
        throw <| IO.userError s!"Missing theorem {n}"
      todo := todo.push n
  let mut seen : NameSet := {}
  let mut i := 0
  while i < todo.size do
    let n := todo[i]!
    i := i+1
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
    let kind := if c.isUnsafe then "unsafe" else if c.isPartial then "partial" else
      match c with
      | .axiomInfo _ => "axiom"
      | .thmInfo _ => "thm"
      | .defnInfo _ => "def"
      | .ctorInfo _ => "ctor"
      | .inductInfo _ => "induct"
      | .opaqueInfo _ => "opaque"
      | .recInfo _ => "rec"
      | _ => "other"
    let deps := c.getUsedConstantsAsSet.toList
    IO.println <| String.intercalate "\t" (kind :: n.toString :: deps.map (·.toString))
    for a in deps do
      if !seen.contains a then todo := todo.push a
