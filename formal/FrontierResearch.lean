import FrontierResearch.Compiler.Controls
import FrontierResearch.Tarski.Validity
import FrontierResearch.Family.Carriers
import FrontierResearch.Family.Boundary
import FrontierResearch.Family.Reverse
import FrontierResearch.Chain
import FrontierResearch.Kripke
import FrontierResearch.Conserve.Transfer
import FrontierResearch.Stacks
import FrontierResearch.HR

namespace FrontierResearch
open Rules HR Control Ty Sys

theorem omega_iff (s : Sys) : Inhab (s := s) w ↔ s = HR := by
  constructor
  · intro h
    cases s with
    | HR => rfl
    | _ => exact False.elim (negative _ (by intro e; cases e) h)
  · intro e
    cases e
    exact hr_all w

end FrontierResearch
