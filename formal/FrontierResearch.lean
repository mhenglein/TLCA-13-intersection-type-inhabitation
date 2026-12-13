import FrontierResearch.Compiler.Controls
import FrontierResearch.Recognition.Extended
import FrontierResearch.Computability.Standard
import FrontierResearch.Tarski.Validity
import FrontierResearch.Boolean.Decision
import FrontierResearch.Family.Carriers
import FrontierResearch.Family.Applications
import FrontierResearch.Extensions
import FrontierResearch.TwoNames.Corollary
import FrontierResearch.Family.Reduction
import FrontierResearch.OneAtom.Alphabet
import FrontierResearch.Chain
import FrontierResearch.Kripke
import FrontierResearch.Conserve.Transfer
import FrontierResearch.Boolean.Controls
import FrontierResearch.Reflection
import FrontierResearch.Transfer
import FrontierResearch.Stacks
import FrontierResearch.Projections
import FrontierResearch.Regular
import FrontierResearch.Recursive.Reduction
import FrontierResearch.HR
import FrontierResearch.Control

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
