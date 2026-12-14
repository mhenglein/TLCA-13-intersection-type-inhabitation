import FrontierResearch.Computability.Codes
import FrontierResearch.Recursive.Syntax

namespace FrontierResearch.Computability
open Tree

def rawCode : Recursive.Syntax.Ty → Tree
  | .atom i => atom i
  | .arr a b => arr (rawCode a) (rawCode b)
  | .meet a b => meet (rawCode a) (rawCode b)

theorem raw_inj : Function.Injective rawCode := by
  intro a
  induction a <;> intro b e <;> cases b <;>
    simp [rawCode,atom,arr,meet,numeral] at e
  · exact congrArg _ (numeral_injective e)
  all_goals congr 1 <;> solve_by_elim [e.1,e.2]

end FrontierResearch.Computability
