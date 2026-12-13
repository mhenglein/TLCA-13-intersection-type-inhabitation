import Lean.Elab.Print
import Lean.Data.Json
import FrontierResearch

open Lean Elab Command

/- Read the same inventory as the independent checker. Resolve names in
    the compiled environment, including the actual defining module. -/
run_cmd do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile "audit.json"))
  let ds ← IO.ofExcept ((json.getObjVal? "declarations").bind Json.getArr?)
  let env ← getEnv
  for d in ds do
    let name := (← IO.ofExcept ((d.getObjVal? "name").bind Json.getStr?)).toName
    let some idx := env.getModuleIdxFor? name
      | throwError "expected imported declaration {name}"
    logInfo m!"origin {name} {env.header.moduleNames[idx.toNat]!}"
    let id := mkIdent name
    elabCommand (← `(#print axioms $id:ident))

/- Sweep project declarations outside the public inventory as well. This
   covers private helpers, auxiliary equations and unused declarations. -/
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (n, _) in env.constants.map₁ do
    let some idx := env.getModuleIdxFor? n | continue
    unless (`FrontierResearch).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    for a in ← collectAxioms n do
      unless #[`propext, `Quot.sound, `Classical.choice].contains a do
        throwError "unexpected axiom {a} in {n}"
    count := count + 1
  logInfo m!"project declarations checked: {count}"
