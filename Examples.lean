import QuantifierPolymorphism
import Paper.Cost

/-! Small executable checks of the running examples. The general proofs are
in the imported modules. A failed check makes this file fail to compile. -/
namespace Demo
open QP QP.Role QP.Gadget

def exampleTree : Tree Nat :=
  let live := fun s => Tree.node s [Tree.node 0 []]
  .node 0 [.node 0 [.node 0 [], live 1], .node 1 [live 0, live 1]]

-- Both constant targets agree. With one coordinate the algorithm
-- accepts decision 0 and rejects decision 1.
#guard (solve [E,U,C] 0 exampleTree).1 == false
#guard (solve [E,U,C] 1 exampleTree).1
#guard (solve [E,U,C] 1 exampleTree).2.kids.map (fun s => s.val.2) == [true,false]
#guard (solve [E,U,C] 3 exampleTree).1
#guard !checkEasy [E,U,C] exampleTree
#guard depth [E,U,C] == 1
#guard depth [E,U,E,C] == 2
#guard decide (Hard [E,U,E,C])
#guard !decide (Hard [E,U,C])

def oneEdge : List (List Nat) := [[0,1]]
def triangle : List (List Nat) := [[0,1],[1,2],[2,0]]
def marksZero : Label Nat → Bool
  | .pt 0 => true
  | _ => false
#guard deadEnds (base .first) (gadget .first oneEdge) == 1
#guard separates (base .first) (gadget .first oneEdge) marksZero
#guard !separates (base .first) (gadget .first triangle) marksZero
#guard (solve (base .first) 1 (gadget .first triangle)).1
end Demo

namespace Checks
open QP QP.Role
#guard (Cost.algorithm [E,U,C] 0 Demo.exampleTree).val.1 == false
#guard (Cost.algorithm [E,U,C] 1 Demo.exampleTree).val.1
#guard (Cost.algorithm [E,U,C] 1 Demo.exampleTree).val.2.kids.map (fun s => s.val.2) == [true,false]
#guard (Cost.algorithm [C] 1 (Tree.node 0 [])).val.1
#guard (Cost.algorithm [] 0 (Tree.node 0 [])).val.1 == false
#guard (Cost.algorithm [E,U,C] 1 Demo.exampleTree).ticks ≤ 12*Cost.inputSize [E,U,C] Demo.exampleTree
end Checks
