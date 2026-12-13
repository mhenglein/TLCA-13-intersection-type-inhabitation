import Lean.Elab.Print
import FrontierResearch

open Lean Elab Command

/-- Check where each theorem was defined, even when files share a namespace. -/
elab "#audit " id:ident : command => do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? id.getId
    | throwErrorAt id "expected an imported declaration"
  logInfo m!"origin {id.getId} {env.header.moduleNames[idx.toNat]!}"
  elabCommand (← `(#print axioms $id:ident))

#audit FrontierResearch.Rules.positive
#audit FrontierResearch.HR.tower_scoped
#audit FrontierResearch.HR.tower_has
#audit FrontierResearch.HR.hr_all
#audit FrontierResearch.Control.monotone
#audit FrontierResearch.Control.sound
#audit FrontierResearch.Control.negative
#audit FrontierResearch.omega_iff
#audit FrontierResearch.Recursive.Syntax.wellScoped
#audit FrontierResearch.Recursive.Machine.deterministic
#audit FrontierResearch.Recursive.Machine.read_function
#audit FrontierResearch.Recursive.Model.weaken
#audit FrontierResearch.Recursive.Model.back
#audit FrontierResearch.Recursive.Model.reflect_reify
#audit FrontierResearch.Recursive.Conversion.compatible
#audit FrontierResearch.Recursive.Conversion.fundamental
#audit FrontierResearch.Recursive.Conversion.recover
#audit FrontierResearch.Recursive.Conversion.conservative
#audit FrontierResearch.Recursive.Reduction.bounded
#audit FrontierResearch.Recursive.Reduction.reduction
#audit FrontierResearch.Recursive.Reduction.loop_yes
#audit FrontierResearch.Recursive.Reduction.atom_no
#audit FrontierResearch.Recursive.Reduction.loop_no
#audit FrontierResearch.Regular.old_transfer
#audit FrontierResearch.Regular.compatible_tree
#audit FrontierResearch.Regular.tree_conservative
#audit FrontierResearch.Regular.tree_reduction
#audit FrontierResearch.Regular.twins_equal
#audit FrontierResearch.Regular.mixed_different
#audit FrontierResearch.Projections.mono
#audit FrontierResearch.Projections.paired
#audit FrontierResearch.Projections.separate
#audit FrontierResearch.Projections.truth
#audit FrontierResearch.Projections.incompatible
#audit FrontierResearch.Projections.four
#audit FrontierResearch.Projections.pair_from_source
#audit FrontierResearch.Projections.source_meet
#audit FrontierResearch.Stacks.unique
#audit FrontierResearch.Stacks.mono
#audit FrontierResearch.Stacks.sound
#audit FrontierResearch.Stacks.forced
#audit FrontierResearch.Stacks.build
#audit FrontierResearch.Stacks.criterion
#audit FrontierResearch.Stacks.decide_tests
#audit FrontierResearch.Stacks.three_fail
#audit FrontierResearch.Transfer.Change.sub
#audit FrontierResearch.Transfer.Change.typed
#audit FrontierResearch.Transfer.Change.closed
#audit FrontierResearch.Transfer.toScott
#audit FrontierResearch.Transfer.toDHM
#audit FrontierResearch.Transfer.toCDZ
#audit FrontierResearch.Transfer.order_iff
#audit FrontierResearch.Transfer.typing_iff
#audit FrontierResearch.Transfer.inhab_iff
#audit FrontierResearch.Transfer.identity_loss
#audit FrontierResearch.Reflection.right
#audit FrontierResearch.Reflection.left
#audit FrontierResearch.Reflection.paired
#audit FrontierResearch.Reflection.erased
#audit FrontierResearch.Reflection.restored
#audit FrontierResearch.Reflection.impossible
#audit FrontierResearch.Reflection.both
#audit FrontierResearch.Boolean.project
#audit FrontierResearch.Boolean.Tower.spec
#audit FrontierResearch.Boolean.Tower.monotone
#audit FrontierResearch.Boolean.expose
#audit FrontierResearch.Boolean.Tower.sound
#audit FrontierResearch.Boolean.Tower.necessary
#audit FrontierResearch.Boolean.close_paths
#audit FrontierResearch.Boolean.apply_spine
#audit FrontierResearch.Boolean.Matrix.refine_loss
#audit FrontierResearch.Boolean.Matrix.batch
#audit FrontierResearch.Boolean.Matrix.next
#audit FrontierResearch.Boolean.Run.ready
#audit FrontierResearch.Boolean.countermodel
#audit FrontierResearch.Boolean.characterization
#audit FrontierResearch.Boolean.compiled
#audit FrontierResearch.Boolean.reduction
#audit FrontierResearch.Boolean.Controls.opposite
#audit FrontierResearch.Boolean.Controls.nested
#audit FrontierResearch.Boolean.Controls.ground
#audit FrontierResearch.Boolean.Controls.unrestricted
#audit FrontierResearch.Boolean.small_fun
