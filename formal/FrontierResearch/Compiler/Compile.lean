import FrontierResearch.Compiler.Bisimulation
import FrontierResearch.Compiler.Extension
import FrontierResearch.Compiler.Finite

/-! Finite verifies the two modes over the five original alphabets.
    These corollaries compile the recursive search instances. -/

namespace FrontierResearch.Compiler
open Computability Recursive.Syntax
open Recognition
variable {s : Rules.Sys} {k : Tree} {L H : Theory} {p : Nat → Prop} {R : OneAtom.Relation}

theorem curry_search [DecidablePred p] (l : Presents p L) (r : Implements H k R)
    (c : Curry.Conversion R) (a : Ty) :
    accepts (fixed (curry L H) k) (serialize (rawCode a)) ↔ ∃ m, Curry.run p c a = some m :=
  (fixed_iff ..).trans ((curry_iff l r a).trans (Curry.run_iff c a).symm)

theorem extended_search (s) (r : Implements H k R) (c : Curry.Conversion R) (a : Ty) :
    accepts (fixed (extension s H) k) (serialize (rawCode a)) ↔
      ∃ m, Recognition.Extended.run s c a = some m :=
  (fixed_iff ..).trans ((extension_iff s r a).trans (Recognition.Extended.run_iff s c a).symm)

def groundMachine := joint (curry allTypes groundRules)
def treeMachine := joint (curry allTypes Tables.rules)

theorem ground_search (E : Equations) (a : Ty) :
    accepts groundMachine (serialize (.node (equationsHeader E) (rawCode a))) ↔
      ∃ m, Curry.run (fun _ => True) (Curry.ground E) a = some m :=
  (joint_iff ..).trans ((curry_iff all_present (ground E) a).trans
    (Curry.run_iff (Curry.ground E) a).symm)

theorem tree_search (d : TableInput) (a : Ty) :
    accepts treeMachine (serialize (.node (tableHeader d) (rawCode a))) ↔
      ∃ m, Curry.run (fun _ => True) (Curry.unfolding d.2) a = some m :=
  (joint_iff ..).trans ((curry_iff all_present (Tables.unfolding d.2) a).trans
    (Curry.run_iff (Curry.unfolding d.2) a).symm)

end FrontierResearch.Compiler
