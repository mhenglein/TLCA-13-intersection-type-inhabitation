import FrontierResearch.Recognition.Order
import FrontierResearch.Computability.RawCode

namespace FrontierResearch.Recognition.Curry
open Computability Tree Recursive.Syntax

deriving instance DecidableEq for Ty

def read : Tree → Ty := readPublic .atom .arr .meet

@[simp] theorem read_raw (A : Ty) : read (rawCode A) = A := by
  unfold read
  induction A <;> simp [rawCode, Computability.atom, Computability.arr, Computability.meet,
    readPublic, numeral, *]

end FrontierResearch.Recognition.Curry
