import Lean
import QuantifierPolymorphism

/- Compare kernel types independently of pretty printing and bound names.
   A de Bruijn index still records which binder binds each occurrence. -/
open Lean
namespace Compare
def text (e : Expr) : String :=
  match e with
  | .bvar i => "#" ++ toString i
  | .fvar v => "F" ++ toString v.name
  | .mvar v => "M" ++ toString v.name
  | .sort l => "S" ++ toString l
  | .const n ls => toString n ++ "{" ++ String.intercalate "," (ls.map toString) ++ "}"
  | .app f x => "(" ++ text f ++ " " ++ text x ++ ")"
  | .lam _ a b _ => "(L " ++ text a ++ " " ++ text b ++ ")"
  | .forallE _ a b _ => "(A " ++ text a ++ " " ++ text b ++ ")"
  | .letE _ t v b _ => "(let " ++ text t ++ " " ++ text v ++ " " ++ text b ++ ")"
  | .lit (.natVal n) => "n" ++ toString n
  | .lit (.strVal s) => "s" ++ reprStr s
  | .mdata _ e => text e
  | .proj n i e => "(." ++ toString n ++ "." ++ toString i ++ " " ++ text e ++ ")"

run_cmd do
  let src ← IO.FS.readFile "QuantifierPolymorphism.lean"
  let env ← getEnv
  for line in src.splitOn "\n" do
    if line.startsWith "#print axioms " then
      let k := (toString (line.drop 14)).toName
      let some c := env.find? k | throwError "Missing declaration {k}"
      IO.println s!"{k}\t{text c.type}"
end Compare

-- In unroll an automatically numbered proof discharges a Fin bound.
-- Export the type of that proof separately for the cross-version check.
run_cmd do
  let env ← getEnv
  let some c := env.find? `QP.unroll | throwError "Missing unroll"
  let some (.const name _) := c.type.find? (fun e => match e with
    | .const n _ => (toString n).startsWith "QP.unroll._proof_"
    | _ => false) | throwError "Missing generated proof"
  let some d := env.find? name | throwError "Missing proof {name}"
  IO.println s!"{name}\t{Compare.text d.type}"
