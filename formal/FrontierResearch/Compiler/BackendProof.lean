import FrontierResearch.Compiler.Backend

namespace FrontierResearch.Compiler

open Computability
open Backend

namespace Backend

/-! Semantic readback for the sparse event log.  These definitions are kept
    separate from the table generator so the reflection proof can use the
    same log operations as the machine phases. -/

def liveEvent (r : Nat) (x : Nat) : Option Bool :=
  if x = event r false then some false
  else if x = event r true then some true
  else none

def stackOf (r : Nat) (log : List Nat) : Word :=
  log.filterMap (liveEvent r)

def decode (log : List Nat) : Regs := fun r => stackOf r log

def inputLog (w : Word) : List Nat := w.map Computability.inputSymbol

def pushLog (r : Nat) (v : Bool) (log : List Nat) : List Nat :=
  event r v :: log

def markFirst (f : Nat → Option Bool) (h : Nat) : List Nat → List Nat
  | [] => [0]
  | x :: xs =>
      if x = 0 then x :: xs
      else match f x with
        | none => x :: markFirst f h xs
        | some _ => h :: xs

def popLog (b r : Nat) (log : List Nat) : List Nat :=
  markFirst (liveEvent r) (hole b) log

def firstSome (f : Nat → Option Bool) (h : Nat) : List Nat → Option Bool
  | [] => none
  | x :: xs =>
      if x = 0 then none
      else if x = h then firstSome f h xs
      else match f x with
        | none => firstSome f h xs
        | some v => some v

def firstEventB (b r : Nat) (log : List Nat) : Option Bool :=
  firstSome (liveEvent r) (hole b) log

def stepLog (p : Code) (q : Nat) (log : List Nat) : Option (Nat × List Nat) :=
  match fetch p q with
  | .halt => none
  | .jump j => some (j, log)
  | .push r v j => some (j, pushLog r v log)
  | .pop r e z o =>
      match firstEventB (bound p) r log with
      | none => some (e, popLog (bound p) r log)
      | some v => some (if v then o else z, popLog (bound p) r log)

def boundary (p : Code) (q : Nat) (log : List Nat) : Configuration :=
  { state := (device p).pc (some (.ctl q))
    tape := { left := [], head := 0, right := log } }

def initialLog (w : Word) : List Nat := inputLog w

end Backend

end FrontierResearch.Compiler
