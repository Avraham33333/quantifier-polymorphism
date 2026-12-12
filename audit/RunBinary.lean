import Paper.Verifier
import Paper.Conversion
open BitModel BitModel.Tape QP.Role
set_option autoImplicit false
namespace Trial

def strings : Nat → List Bits
  | 0 => [[]]
  | n+1 => let s := strings n
           [] :: (s.map (false::·) ++ s.map (true::·))

def parsing (x : Bits) : Bool :=
  let w := [E,U,E,C]
  let t := parse w x
  fields (pack [x,x,[],[true]]) == [x,x,[],[true]] &&
    checked w x == (legal w t && (write w t == x))

def exampleTree (f : Family) := rename [E,U,E,C] (QP.Gadget.gadget .first f)
def exercise (f : Family) (a : Bool) : Bool :=
  let w := [E,U,E,C]
  let x := write w (exampleTree f)
  let t := parse w x
  let y := Graph.toTree w (Graph.toGraph w x)
  let s := parse w y
  let p := fun u : Bits => u == name (.pt [true])
  let q := fun u : Bits => p u.tail
  checked w x && checked w y && QP.deadEnds w t == 1 && QP.deadEnds w s == 1 &&
    QP.separates w t p == a && QP.separates w s q == a

def stepCheck (x : Bits) : Bool :=
  let m : Machine := [(0,0,1,0,true)]
  let keys := pack [cell 0 0 (initial x 0),cell 1 0 0,takeKey 0 (0,0)]
  verify (tableau m x 1) keys

def mainCheck : IO Unit := do
  let cases := strings 10
  unless cases.all parsing do throw <| IO.userError "framing or parsing"
  unless !checked [E] [] && !checked [E] (write [E] (.node [] [.node [] [],.node [] []])) do
    throw <| IO.userError "malformed string or duplicate siblings"
  unless exercise [[[true],[false]]] true && exercise [[[true]]] false do
    throw <| IO.userError "one-stop graph comparison"
  unless stepCheck [] && !stepCheck [false] && !stepCheck [true] do
    throw <| IO.userError "machine mismatch"
  IO.println s!"Checked {cases.length} bit strings, malformed lists, duplicate siblings, both one-stop examples and three machine inputs."
end Trial
#eval Trial.mainCheck
