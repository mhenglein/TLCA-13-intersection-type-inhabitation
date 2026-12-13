import FrontierResearch.Computability.Tape

namespace FrontierResearch.Compiler

abbrev Word := List Bool
abbrev Regs := Nat → Word

inductive Instr where
  | halt
  | jump (q : Nat)
  | push (r : Nat) (b : Bool) (q : Nat)
  | pop (r empty onFalse onTrue : Nat)
deriving DecidableEq, Repr

abbrev Code := List Instr

def put (s : Regs) (i : Nat) (w : Word) : Regs :=
  fun j => if j = i then w else s j

def init (w : Word) : Regs := put (fun _ => []) 0 w

def fetch (p : Code) (q : Nat) := p[q]?.getD (.jump q)

def act (s : Regs) : Instr → Option (Nat × Regs)
  | .halt => none
  | .jump q => some (q,s)
  | .push i b q => some (q,put s i (b :: s i))
  | .pop i e z o =>
    match s i with
    | [] => some (e,s)
    | b::w => some (if b then o else z,put s i w)

inductive Stops (p : Code) : Nat → Regs → Prop where
  | done {q s} : fetch p q = .halt → Stops p q s
  | step {q s q' s'} : act s (fetch p q) = some (q',s') → Stops p q' s' → Stops p q s

def acceptsCode (p : Code) (w : Word) := Stops p 0 (init w)

end FrontierResearch.Compiler
