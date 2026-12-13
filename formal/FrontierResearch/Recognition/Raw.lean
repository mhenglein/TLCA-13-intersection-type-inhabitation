import FrontierResearch.Recognition.Order
import FrontierResearch.Computability.Types

namespace FrontierResearch.Recognition.Curry
open Computability Tree Recursive.Syntax

deriving instance DecidableEq for Ty

def read : Tree → Ty
  | node leaf i => .atom (index i)
  | node (node leaf leaf) (node a b) => .arr (read a) (read b)
  | node (node leaf (node leaf leaf)) (node a b) => .meet (read a) (read b)
  | _ => .atom 0

@[simp] theorem read_raw (A : Ty) : read (rawCode A) = A := by
  induction A <;> simp [rawCode, Computability.atom, Computability.arr, Computability.meet,
    read, numeral, *]

end FrontierResearch.Recognition.Curry
