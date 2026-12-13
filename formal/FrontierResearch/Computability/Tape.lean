import FrontierResearch.Computability.Programs

namespace FrontierResearch.Computability

open Tree

/-! ## Prefix serialization

`serialize` is a self-delimiting binary word: `false` is the leaf tag and
`true` introduces two recursively serialized children.  The parser carries a
fuel bound so its termination is entirely structural; it returns the first
tree and the unconsumed suffix.
-/

def serialize : Tree → List Bool
  | leaf => [false]
  | node left right => true :: (serialize left ++ serialize right)

def parseFuel : Nat → List Bool → Option (Tree × List Bool)
  | 0, _ => none
  | fuel + 1, [] => none
  | fuel + 1, false :: rest => some (leaf, rest)
  | fuel + 1, true :: rest =>
      match parseFuel fuel rest with
      | none => none
      | some (left, suffix) =>
          match parseFuel fuel suffix with
          | none => none
          | some (right, suffix') => some (node left right, suffix')

def parse (word : List Bool) : Option (Tree × List Bool) :=
  parseFuel word.length word

theorem parseFuel_serialize_append (tree : Tree) {fuel : Nat}
    (suffix : List Bool) (bound : (serialize tree).length ≤ fuel) :
    parseFuel fuel (serialize tree ++ suffix) = some (tree, suffix) := by
  induction tree generalizing fuel suffix with
  | leaf =>
      cases fuel with
      | zero => simp [serialize] at bound
      | succ fuel => simp [parseFuel, serialize]
  | node left right ihLeft ihRight =>
      cases fuel with
      | zero => simp [serialize] at bound
      | succ fuel =>
          simp only [serialize, List.length_cons, List.length_append] at bound ⊢
          have leftBound : (serialize left).length ≤ fuel := by omega
          have rightBound : (serialize right).length ≤ fuel := by omega
          simp [parseFuel, ihLeft (serialize right ++ suffix) leftBound,
            ihRight suffix rightBound, List.append_assoc]

theorem parseFuel_serialize (tree : Tree) {fuel : Nat}
    (bound : (serialize tree).length ≤ fuel) :
    parseFuel fuel (serialize tree) = some (tree, []) := by
  simpa using parseFuel_serialize_append tree [] bound

theorem parse_serialize (tree : Tree) :
    parse (serialize tree) = some (tree, []) := by
  exact parseFuel_serialize tree (Nat.le_refl _)

theorem serialize_injective : Function.Injective serialize := by
  intro left right equal
  have parsed := congrArg parse equal
  rw [parse_serialize left, parse_serialize right] at parsed
  injection parsed with same
  exact (Prod.mk.inj same).1

/-! ## Finite two-sided tape machines

The data below is a deliberately elementary finite-table presentation.  State
and symbol codes are natural numbers below fixed finite bounds.  A tape stores
the nearest cell first on each side of the head.  Empty sides expose the
machine's blank symbol, so left and right moves are defined on every tape.
-/

inductive Move where
  | left
  | stay
  | right
deriving DecidableEq, Repr

structure Transition where
  state : Nat
  read : Nat
  write : Nat
  next : Nat
  move : Move
deriving Repr

structure Tape where
  left : List Nat
  head : Nat
  right : List Nat
deriving Repr

structure Configuration where
  state : Nat
  tape : Tape
deriving Repr

structure TapeMachine where
  stateCount : Nat
  symbolCount : Nat
  blank : Nat
  accept : Nat
  reject : Nat
  transitions : List Transition
  deriving Repr

def WellFormed (machine : TapeMachine) : Prop :=
  (machine.blank < machine.symbolCount) ∧
    (machine.accept < machine.stateCount) ∧
    (machine.reject < machine.stateCount) ∧
    ∀ transition ∈ machine.transitions,
      transition.state < machine.stateCount ∧
      transition.read < machine.symbolCount ∧
      transition.write < machine.symbolCount ∧
      transition.next < machine.stateCount

def Deterministic (machine : TapeMachine) : Prop :=
  ∀ {left right : Transition},
    left ∈ machine.transitions → right ∈ machine.transitions →
    left.state = right.state → left.read = right.read → left = right

def lookup (machine : TapeMachine) (state symbol : Nat) : Option Transition :=
  machine.transitions.find? (fun transition =>
    transition.state = state && transition.read = symbol)

def moveLeft (blank : Nat) (tape : Tape) : Tape :=
  match tape.left with
  | [] => ⟨[], blank, tape.head :: tape.right⟩
  | next :: rest => ⟨rest, next, tape.head :: tape.right⟩

def moveRight (blank : Nat) (tape : Tape) : Tape :=
  match tape.right with
  | [] => ⟨tape.head :: tape.left, blank, []⟩
  | next :: rest => ⟨tape.head :: tape.left, next, rest⟩

def applyMove (blank : Nat) (move : Move) (tape : Tape) : Tape :=
  match move with
  | .left => moveLeft blank tape
  | .stay => tape
  | .right => moveRight blank tape

def step (machine : TapeMachine) (configuration : Configuration) :
    Option Configuration := do
  let transition ← lookup machine configuration.state configuration.tape.head
  pure {
    state := transition.next
    tape := applyMove machine.blank transition.move
      { configuration.tape with head := transition.write }
  }

def encodeNat : Nat → Tree := numeral

def encodeList : List Nat → Tree
  | [] => leaf
  | head :: tail => node (encodeNat head) (encodeList tail)

def encodeTape (tape : Tape) : Tree :=
  node (encodeList tape.left)
    (node (encodeNat tape.head) (encodeList tape.right))

def encodeConfiguration (configuration : Configuration) : Tree :=
  node (encodeNat configuration.state) (encodeTape configuration.tape)

def inputSymbol (bit : Bool) : Nat :=
  if bit then 2 else 1

def initialTape (blank : Nat) : List Bool → Tape
  | [] => ⟨[], blank, []⟩
  | bit :: rest => ⟨[], inputSymbol bit, rest.map inputSymbol⟩

def initialConfiguration (machine : TapeMachine) (word : List Bool) : Configuration :=
  ⟨0, initialTape machine.blank word⟩

inductive Outcome where
  | accept
  | reject
deriving DecidableEq, Repr

inductive Runs (machine : TapeMachine) : Configuration → Outcome → Prop where
  | accept {configuration} (state : configuration.state = machine.accept) :
      Runs machine configuration .accept
  | reject {configuration} (state : configuration.state = machine.reject) :
      Runs machine configuration .reject
  | step {configuration transition next result} :
      configuration.state ≠ machine.accept →
      configuration.state ≠ machine.reject →
      lookup machine configuration.state configuration.tape.head = some transition →
      next = {
        state := transition.next
        tape := applyMove machine.blank transition.move
          { configuration.tape with head := transition.write }
      } →
      Runs machine next result →
      Runs machine configuration result

def accepts (machine : TapeMachine) (word : List Bool) : Prop :=
  Runs machine (initialConfiguration machine word) .accept

def rejects (machine : TapeMachine) (word : List Bool) : Prop :=
  Runs machine (initialConfiguration machine word) .reject

def decides (machine : TapeMachine) (predicate : List Bool → Prop) : Prop :=
  ∀ word,
    (accepts machine word ∧ predicate word) ∨
      (rejects machine word ∧ ¬ predicate word)

/-! ## The generic tree runner

The finite-table compiler is deliberately represented by its exact checked
contract: `RealizesStep` says that a finite `Prog` implements one machine
step on encoded configurations.  The runner and the transfer theorem below
do not assume universality or an oracle.  They use only `Eval.search` and the
contract.  A separate compiler can discharge this contract for a concrete
finite transition-table representation.
-/

def haltTag (outcome : Outcome) : Tree :=
  node leaf (match outcome with
    | .accept => boolYes
    | .reject => boolNo)

def continueTag (configuration : Configuration) : Tree :=
  node (node leaf leaf) (encodeConfiguration configuration)

def stepOutput (machine : TapeMachine) (configuration : Configuration) :
    Option Tree :=
  if configuration.state = machine.accept then
    some (haltTag .accept)
  else if configuration.state = machine.reject then
    some (haltTag .reject)
  else
    match step machine configuration with
    | none => none
    | some next => some (continueTag next)

def RealizesStep (machine : TapeMachine) (program : Prog) : Prop :=
  ∀ configuration output,
    Eval program (encodeConfiguration configuration) output ↔
      stepOutput machine configuration = some output

def runner (stepProgram : Prog) : Prog := search stepProgram

def outcomeTree : Outcome → Tree
  | .accept => boolYes
  | .reject => boolNo

def TreeDecides (program : Prog) (predicate : Tree → Prop) : Prop :=
  ∀ tree,
    (Eval program tree boolYes ↔ predicate tree) ∧
      (Eval program tree boolNo ↔ ¬ predicate tree)

def TreeDecidesOn {α : Type} (program : Prog) (code : α → Tree)
    (predicate : α → Prop) : Prop :=
  ∀ x,
    (Eval program (code x) boolYes ↔ predicate x) ∧
      (Eval program (code x) boolNo ↔ ¬ predicate x)

theorem stepOutput_accept {machine : TapeMachine} {configuration : Configuration}
    (state : configuration.state = machine.accept) :
    stepOutput machine configuration = some (haltTag .accept) := by
  simp [stepOutput, state]

theorem stepOutput_reject {machine : TapeMachine} {configuration : Configuration}
    (acceptReject : machine.reject ≠ machine.accept)
    (state : configuration.state = machine.reject) :
    stepOutput machine configuration = some (haltTag .reject) := by
  have notAccept : configuration.state ≠ machine.accept := by
    intro h
    apply acceptReject
    exact state.symm.trans h
  simp [stepOutput, state, notAccept, acceptReject, haltTag, boolYes, boolNo]

theorem step_eq_some {machine : TapeMachine} {configuration : Configuration}
    {transition : Transition} {next : Configuration}
    (lookupTransition :
      lookup machine configuration.state configuration.tape.head = some transition)
    (nextValue : next = {
      state := transition.next
      tape := applyMove machine.blank transition.move
        { configuration.tape with head := transition.write }
    }) :
    step machine configuration = some next := by
  simp [step, lookupTransition, nextValue]

theorem stepOutput_step {machine : TapeMachine} {configuration next : Configuration}
    {transition : Transition}
    (notAccept : configuration.state ≠ machine.accept)
    (notReject : configuration.state ≠ machine.reject)
    (lookupTransition :
      lookup machine configuration.state configuration.tape.head = some transition)
    (nextValue : next = {
      state := transition.next
      tape := applyMove machine.blank transition.move
        { configuration.tape with head := transition.write }
    }) :
    stepOutput machine configuration = some (continueTag next) := by
  have stepValue := step_eq_some lookupTransition nextValue
  simp [stepOutput, notAccept, notReject, stepValue]

theorem eval_runner_of_run {machine : TapeMachine} {stepProgram : Prog}
    (acceptReject : machine.reject ≠ machine.accept)
    (realizer : RealizesStep machine stepProgram)
    {configuration : Configuration} {outcome : Outcome}
    (run : Runs machine configuration outcome) :
    Eval (runner stepProgram) (encodeConfiguration configuration)
      (outcomeTree outcome) := by
  induction run with
  | accept state =>
      unfold runner
      apply Eval.search_done
      apply (realizer _ _).mpr
      exact stepOutput_accept state
  | reject state =>
      unfold runner
      apply Eval.search_done
      apply (realizer _ _).mpr
      exact stepOutput_reject acceptReject state
  | @step configuration transition next result notAccept notReject lookupTransition nextValue run ih =>
      unfold runner
      apply Eval.search_more (marker := leaf) (next := leaf)
      · apply (realizer _ _).mpr
        exact stepOutput_step notAccept notReject lookupTransition nextValue
      · simpa [runner, outcomeTree] using ih

theorem tree_decides_of_machine
    {α : Type} {machine : TapeMachine} {stepProgram inputProgram : Prog}
    {code : α → Tree} {predicate : α → Prop}
    (_wellFormed : WellFormed machine)
    (_deterministic : Deterministic machine)
    (acceptReject : machine.reject ≠ machine.accept)
    (realizer : RealizesStep machine stepProgram)
    (inputRealizer : ∀ x : α,
      Eval inputProgram (code x)
        (encodeConfiguration (initialConfiguration machine (serialize (code x)))))
    (machineDecides : ∀ x : α,
      (accepts machine (serialize (code x)) ∧ predicate x) ∨
        (rejects machine (serialize (code x)) ∧ ¬ predicate x)) :
    TreeDecidesOn (compose (runner stepProgram) inputProgram) code predicate := by
  intro x
  constructor
  · constructor
    · intro yes
      rcases machineDecides x with accepted | rejected
      · exact accepted.2
      · have no : Eval (compose (runner stepProgram) inputProgram) (code x) boolNo :=
          Eval.compose (inputRealizer x)
            (eval_runner_of_run acceptReject realizer rejected.1)
        have equal := eval_deterministic yes no
        exfalso
        simpa [boolYes, boolNo] using equal
    · intro xPredicate
      rcases machineDecides x with accepted | rejected
      · exact Eval.compose (inputRealizer x)
          (eval_runner_of_run acceptReject realizer accepted.1)
      · exact False.elim (rejected.2 xPredicate)
  · constructor
    · intro no
      intro xPredicate
      rcases machineDecides x with accepted | rejected
      · have yes : Eval (compose (runner stepProgram) inputProgram) (code x) boolYes :=
          Eval.compose (inputRealizer x)
            (eval_runner_of_run acceptReject realizer accepted.1)
        have equal := eval_deterministic yes no
        exfalso
        simpa [boolYes, boolNo] using equal
      · exact rejected.2 xPredicate
    · intro noPredicate
      rcases machineDecides x with accepted | rejected
      · exact False.elim (noPredicate accepted.2)
      · exact Eval.compose (inputRealizer x)
          (eval_runner_of_run acceptReject realizer rejected.1)

/-! ## Concrete boundary controls -/

theorem serialize_leaf : serialize leaf = [false] := rfl

theorem serialize_node (left right : Tree) :
    serialize (node left right) = true :: serialize left ++ serialize right := rfl

theorem moveLeft_blank (blank head : Nat) (right : List Nat) :
    moveLeft blank ⟨[], head, right⟩ = ⟨[], blank, head :: right⟩ := rfl

def acceptMachine : TapeMachine :=
  { stateCount := 2
    symbolCount := 3
    blank := 0
    accept := 1
    reject := 2
    transitions := [] }

def rejectMachine : TapeMachine :=
  { stateCount := 2
    symbolCount := 3
    blank := 0
    accept := 1
    reject := 2
    transitions := [] }

def leftBlankMachine : TapeMachine :=
  { stateCount := 3
    symbolCount := 3
    blank := 0
    accept := 1
    reject := 2
    transitions :=
      [{ state := 0, read := 0, write := 0, next := 1, move := .left }] }

theorem accept_control (word : List Bool) :
    Runs acceptMachine
      { state := acceptMachine.accept
        tape := initialTape acceptMachine.blank word } .accept := by
  apply Runs.accept
  rfl

theorem reject_control (word : List Bool) :
    Runs rejectMachine
      { state := rejectMachine.reject
        tape := initialTape rejectMachine.blank word } .reject := by
  apply Runs.reject
  rfl

theorem left_blank_control :
    step leftBlankMachine (initialConfiguration leftBlankMachine []) =
      some
        { state := 1
          tape := { left := [], head := 0, right := [0] } } := by
  simp [step, lookup, leftBlankMachine, initialConfiguration, initialTape,
    moveLeft, applyMove]

/-! The initial route stops here until the finite-table compiler is checked. -/

end FrontierResearch.Computability
