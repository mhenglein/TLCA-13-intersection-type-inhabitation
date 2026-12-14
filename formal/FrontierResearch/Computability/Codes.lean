import FrontierResearch.Computability.Machine
import FrontierResearch.Rules

namespace FrontierResearch.Computability
open Tree

/- Labels are unary. In the five indexed systems, w, phi and top
   have labels 0, 1 and 2. In Curry syntax every Nat is an atom. -/
def atom (i : Nat) := node leaf (numeral i)
def arr (a b : Tree) := node (numeral 1) (node a b)
def meet (a b : Tree) := node (numeral 2) (node a b)

variable {s : Rules.Sys}
def tyCode : Rules.Ty s → Tree
  | .w => atom 0
  | .phi _ => atom 1
  | .top _ => atom 2
  | .arr a b => arr (tyCode a) (tyCode b)
  | .meet a b => meet (tyCode a) (tyCode b)

theorem ty_inj : Function.Injective (tyCode (s := s)) := by
  intro a
  induction a <;> intro b e <;> cases b <;>
    simp [tyCode,atom,arr,meet,numeral] at e <;> first | rfl | (congr 1 <;> solve_by_elim [e.1,e.2])

end FrontierResearch.Computability
