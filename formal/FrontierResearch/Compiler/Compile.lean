import FrontierResearch.Compiler.Bisimulation
import FrontierResearch.Compiler.Extension
import FrontierResearch.Compiler.Loop
import FrontierResearch.Compiler.Prefix
import FrontierResearch.Compiler.Simulate

namespace FrontierResearch.Compiler
open Computability Recursive.Syntax
open Recognition
variable {s : Rules.Sys} {k : Tree} {L H : Theory} {p : Nat → Prop} {R : OneAtom.Relation}

/-- Compile a joint query (header, type) or specialize the same proof
    rules to a fixed header. The input word is never preprocessed off tape. -/
def joint (L : Theory) := machine (prepend (engine L) [true,false])
def fixed (L : Theory) (k : Tree) :=
  machine (prepend (engine L) (true :: false :: true :: serialize k))

def ValidMachine (m : TapeMachine) := WellFormed m ∧ Deterministic m ∧ m.reject ≠ m.accept

theorem joint_ok (L) : ValidMachine (joint L) := machine_ok _
theorem fixed_ok (L k) : ValidMachine (fixed L k) := machine_ok _

theorem joint_iff (L k a) :
    accepts (joint L) (serialize (.node k a)) ↔ Prov L (goal k a) := by
  rw [joint,machine_iff,prepend_iff]
  exact engine_iff L (goal k a)

theorem fixed_iff (L k a) :
    accepts (fixed L k) (serialize a) ↔ Prov L (goal k a) := by
  rw [fixed,machine_iff,prepend_iff]
  exact engine_iff L (goal k a)

def compile (s : Rules.Sys) (mode : Recognition.Mode) := fixed (indexed s mode) .leaf

theorem compile_ok (s mode) : ValidMachine (compile s mode) := fixed_ok _ _

theorem compile_iff (mode) (a : Rules.Ty s) :
    accepts (compile s mode) (serialize (tyCode a)) ↔ ∃ m, Recognition.search mode a = some m :=
  (fixed_iff ..).trans (indexed_iff mode a)

theorem compile_full (a : Rules.Ty s) :
    accepts (compile s .full) (serialize (tyCode a)) ↔ Rules.Inhab a :=
  (compile_iff ..).trans (Recognition.search_iff a)

theorem compile_bare (a : Rules.Ty s) :
    accepts (compile s .bare) (serialize (tyCode a)) ↔ Family.Plain a :=
  (compile_iff ..).trans (Recognition.bare_search_iff a)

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
