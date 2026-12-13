import FrontierResearch.Compiler.Device

namespace FrontierResearch.Compiler

open Computability

namespace Backend

/-! A sparse event-log representation of the registers.

    The tape head is at the blank boundary immediately to the left of the
    log.  A nonblank cell `2*r+1` or `2*r+2` records a false or true push on
    register `r`; `hole` records a pop.  New pushes are written at the
    boundary.  A pop scans right to the first still-live event for its
    register and replaces it by a hole.  Thus the first live event for a
    register is exactly its stack top.  This avoids moving the existing log,
    while retaining a finite alphabet for every finite program.
-/

abbrev Word := Compiler.Word
abbrev Regs := Compiler.Regs
abbrev Code := Compiler.Code

def instrMax : Instr → Nat
  | .halt => 0
  | .jump q => q
  | .push r _ q => max r q
  | .pop r e z o => max r (max e (max z o))

def bound (p : Code) : Nat :=
  Nat.succ (p.foldl (fun n i => max n (instrMax i)) 0)

def event (r : Nat) (v : Bool) : Nat :=
  if r = 0 then (if v then 2 else 1) else 2 * r + if v then 3 else 2

def hole (_b : Nat) : Nat := 3
def symbols (b : Nat) : Nat := 2 * b + 2

inductive Phase where
  | init
  | ctl (q : Nat)
  | push (q r : Nat) (v : Bool)
  | scan (r empty onFalse onTrue : Nat)
  | hit (q : Nat)
  | miss (q : Nat)
deriving DecidableEq, Repr

def bits : List Bool := [false, true]

def states (b : Nat) : List Phase :=
  [Phase.init] ++ (List.range b).map Phase.ctl ++
  (List.range b).flatMap (fun q =>
    (List.range b).flatMap (fun r => bits.map (Phase.push q r))) ++
  (List.range b).flatMap (fun r =>
    (List.range b).flatMap (fun e =>
      (List.range b).flatMap (fun z =>
        (List.range b).flatMap (fun o =>
          [Phase.scan r e z o])))) ++
  (List.range b).map Phase.hit ++ (List.range b).map Phase.miss

def keep (q : Phase) (x : Nat) (move : Move) : Option Phase × Nat × Move :=
  (some q, x, move)

def action (p : Code) (q : Phase) (x : Nat) : Option Phase × Nat × Move :=
  let b := bound p
  match q with
  | .init =>
      if x = 0 then keep (.ctl 0) 0 .stay
      else if x = event 0 false || x = event 0 true then keep (.ctl 0) x .left
      else keep (.ctl 0) x .stay
  | .ctl q =>
      match fetch p q with
      | .halt => (none, x, .stay)
      | .jump j => keep (.ctl j) x .stay
      | .push r v j =>
          if x = 0 then keep (.ctl j) (event r v) .left
          else keep (.push j r v) x .left
      | .pop r e z o =>
          if x = 0 then keep (.scan r e z o) 0 .right
          else keep (.scan r e z o) x .stay
  | .push q r v =>
      if x = 0 then keep (.ctl q) (event r v) .left
      else keep (.push q r v) x .stay
  | .scan r e z o =>
      if x = 0 then keep (.miss e) 0 .left
      else if x = hole b then keep (.scan r e z o) x .right
      else if x = event r false then keep (.hit z) (hole b) .left
      else if x = event r true then keep (.hit o) (hole b) .left
      else keep (.scan r e z o) x .right
  | .hit q =>
      if x = 0 then keep (.ctl q) 0 .stay else keep (.hit q) x .left
  | .miss q =>
      if x = 0 then keep (.ctl q) 0 .stay else keep (.miss q) x .left

def device (p : Code) : Device Phase where
  start := .init
  states := states (bound p)
  symbols := symbols (bound p)
  δ := action p

def machine (p : Code) : TapeMachine := (device p).machine

theorem machine_ok (p : Code) :
    WellFormed (machine p) ∧ Deterministic (machine p) ∧
      (machine p).reject ≠ (machine p).accept := by
  exact (device p).ok

end Backend

abbrev machine (p : Code) : TapeMachine := Backend.machine p

theorem machine_ok (p : Code) :
    WellFormed (machine p) ∧ Deterministic (machine p) ∧
      (machine p).reject ≠ (machine p).accept :=
  Backend.machine_ok p

end FrontierResearch.Compiler
