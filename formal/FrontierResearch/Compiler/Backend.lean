import FrontierResearch.Compiler.Device

namespace FrontierResearch.Compiler
open Computability
namespace Backend

/-- The tape stores an interleaving of all registers. Blank is 0, the
    untouched input uses 1 and 2, and a deleted entry becomes 3. -/
def event (r : Nat) (v : Bool) := if r = 0 then inputSymbol v else 2*r + if v then 3 else 2
def hole : Nat := 3

def register : Instr → Nat
  | .push r _ _ | .pop r _ _ _ => r
  | _ => 0

def largest : Code → Nat
  | [] => 0
  | i :: p => max (register i) (largest p)

def symbols (p : Code) := 2 * largest p + 4

inductive Phase where
  | init
  | ctl (q : Nat)
  | scan (r empty onFalse onTrue : Nat)
  | back (q : Nat)
deriving DecidableEq, Repr

def targets : Instr → List Nat
  | .jump j | .push _ _ j => [j]
  | .pop _ e z o => [e,z,o]
  | .halt => []

def searches : Instr → List Phase
  | .pop r e z o => [.scan r e z o]
  | _ => []

/-- List only states requested by the instructions, including all targets.
    An out-of-range address implements the same self-loop as stack fetch. -/
def pcs (p : Code) := 0 :: p.flatMap targets
def states (p : Code) :=
  Phase.init :: ((pcs p).map Phase.ctl ++ (pcs p).map Phase.back ++ p.flatMap searches)

def keep (q : Phase) (x : Nat) (m : Move) : Option Phase × Nat × Move := (some q,x,m)

def action (p : Code) (q : Phase) (x : Nat) : Option Phase × Nat × Move :=
  match q with
  | .init => keep (.ctl 0) x (if x = 0 then .stay else .left)
  | .ctl j =>
      match fetch p j with
      | .halt => (none,x,.stay)
      | .jump k => keep (.ctl k) x .stay
      | .push r v k => keep (.ctl k) (event r v) .left
      | .pop r e z o => keep (.scan r e z o) x .right
  | .scan r e z o =>
      if x = 0 then keep (.back e) 0 .left
      else if x = event r false then keep (.back z) hole .left
      else if x = event r true then keep (.back o) hole .left
      else keep (.scan r e z o) x .right
  | .back j => if x = 0 then keep (.ctl j) 0 .stay else keep (.back j) x .left

def device (p : Code) : Device Phase := ⟨.init,states p,symbols p,action p⟩

end Backend

def machine (p : Code) := (Backend.device p).machine

theorem machine_ok (p : Code) :
    WellFormed (machine p) ∧ Deterministic (machine p) ∧
      (machine p).reject ≠ (machine p).accept := (Backend.device p).ok

end FrontierResearch.Compiler
