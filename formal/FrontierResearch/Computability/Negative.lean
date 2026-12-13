import FrontierResearch.Computability.Standard

namespace FrontierResearch.Computability

open Tree Family Family.Closure

/-! ## Recognition of negative instances

`NoNegative code P` says that no finite two-sided tape machine accepts exactly
the `¬ P` inputs encoded by `code`.  The machine is not required to halt on
other inputs, and the definition below imposes no totality assumption.  It is
stronger than needed for the usual well-formed deterministic machines: even a
machine with an arbitrary finite table cannot recognize the complement. -/

def NoNegative {α : Type} (code : α → Tree) (P : α → Prop) : Prop :=
  ¬ ∃ m : TapeMachine, m.reject ≠ m.accept ∧
    ∀ x, accepts m (serialize (code x)) ↔ ¬ P x

/- A negative recognizer would recognize the complement of the diagonal source
 after composing it with the finite source compiler, the input loader and the
 runner.  The reverse runner lemma is essential here: acceptance of the
 compiled program yields an actual finite accepting run, even when the machine
 may diverge elsewhere. -/
theorem fromDyadic {α : Type} {code : α → Tree} {P : α → Prop}
    (f : NatDyad → α) (compiler : Prog)
    (run : ∀ a, Eval compiler (dyCode a) (code (f a)))
    (correct : ∀ a, a.Valid ↔ P (f a)) : NoNegative code P := by
  rintro ⟨machine, acceptReject, recognizes⟩
  let generator : Prog := compose inputP (compose compiler generate)
  let self : Prog := compose (runner (stepP machine)) generator
  let diagonal : α := f (Horn.formula self)
  have generated : Eval generator self
      (encodeConfiguration
        (initialConfiguration machine (serialize (code diagonal)))) := by
    exact .compose
      (.compose (generate_run self) (run _))
      (load_input machine _)
  have valid : D self ↔ P diagonal :=
    (Horn.reduction self).trans (correct _)
  have runs : D self ↔ accepts machine (serialize (code diagonal)) := by
    refine Iff.trans ?_ (eval_runner_accept_iff acceptReject (realizes machine) _)
    constructor
    · intro h
      obtain ⟨_,e,r⟩ := eval_compose.mp
        (show Eval (compose (runner (stepP machine)) generator) self leaf from h)
      exact eval_deterministic e generated ▸ r
    · exact fun h => .compose generated h
  exact iff_not_self (valid.symm.trans (runs.trans (recognizes diagonal)))

/- The standard family compiler has a single theorem for each of the three
systems.  Keeping the system parameter here exposes the full and restricted
targets without adding a second reduction. -/

theorem full_neg {s : Rules.Sys} (z : Kit s) :
    NoNegative (tyCode (s := s)) Rules.Inhab :=
  fromDyadic (fun a => problem z a.closed)
    (typeProg (atom 0) (atom 1)) (family_run z) (NatDyad.family_iff z)

theorem restricted_neg {s : Rules.Sys} (z : Kit s) :
    NoNegative (fun a : {A : Rules.Ty s // ∃ c, A = .arr c .w ∧ Shape c} =>
      tyCode a.val) (fun a => Rules.Inhab a.val) :=
  fromDyadic (fun a => ⟨problem z a.closed, restricted z a.closed⟩)
    (typeProg (atom 0) (atom 1)) (family_run z)
    (NatDyad.family_iff z)

/- `Plain` is the six-rule bare typing judgment.  The input grammar remains
the same restricted arrow family as above. -/
theorem bare_neg {s : Rules.Sys} (z : Kit s) :
    NoNegative (fun a : {A : Rules.Ty s // ∃ c, A = .arr c .w ∧ Shape c} =>
      tyCode a.val) (fun a => Plain a.val) :=
  fromDyadic (fun a => ⟨problem z a.closed, restricted z a.closed⟩)
    (typeProg (atom 0) (atom 1)) (family_run z)
    (fun a => ⟨fun v =>
        TwoNames.valid_plain z _ (a.valid_iff_closed.mp v),
      fun u => (NatDyad.family_iff z a).mpr u.inhab⟩)

open Recursive.Syntax

theorem raw_neg : NoNegative rawCode (Closed Eq) :=
  fromDyadic (fun a => TwoNames.target a.closed) (typeProg (atom 0) (atom 1))
    raw_run (fun a => a.valid_iff_closed.trans (TwoNames.raw _))

theorem extended_ground_neg (s : Rules.Sys) :
    NoNegative (fun t : {A : Ty // Extensions.Legal s A} => rawCode t.val)
     (fun t => (Extensions.Inhab s (Eqv TwoNames.equations)) t.val) :=
  fromDyadic (fun a => ⟨TwoNames.target a.closed,Extensions.input s _⟩)
    (typeProg (atom 0) (atom 1)) raw_run (NatDyad.extensions_ground_iff s)

theorem extended_trees_neg (s : Rules.Sys) :
    NoNegative (fun t : {A : Ty // Extensions.Legal s A} => rawCode t.val)
     (fun t => (Extensions.Inhab s TwoNames.tree) t.val) :=
  fromDyadic (fun a => ⟨TwoNames.target a.closed,Extensions.input s _⟩)
    (typeProg (atom 0) (atom 1)) raw_run (NatDyad.extensions_trees_iff s)

theorem ground_neg (E : Equations) :
    NoNegative rawCode (Closed (Eqv E)) := by
  let i := Recursive.Reduction.cutoff E
  exact fromDyadic (fun a => TwoNames.one i a.closed) (oneProg i)
    (one_run i) (NatDyad.two_names_any_ground (Recursive.Reduction.bounded E))

theorem regular_neg {i} (d : Regular.Table i) :
    NoNegative rawCode (Closed (Regular.TreeEq d)) :=
  fromDyadic (fun a => TwoNames.one i a.closed) (oneProg i)
    (one_run i) (NatDyad.two_names_any_tree d)

/-! ## Alphabet-restricted variants

The generic theorem keeps the alphabet predicate and conversion relation as
parameters.  Thus the ordinary two-name result, the bare result, each fixed
ground or regular table, and any other supplied spare-alphabet witness all use
the same checked negative-recognition argument. -/

abbrev AlphabetNegative (p : Nat → Prop) (R : OneAtom.Relation) :=
  NoNegative (fun A : {A : Ty // All p A} => rawCode A.val)
    (fun A => OneAtom.InAlphabet p R A.val)

theorem alphabet_neg {p : Nat → Prop} {R : OneAtom.Relation}
    (input : ∀ a : NatDyad, All p (TwoNames.target a.closed))
    (correct : ∀ a : NatDyad, a.Valid ↔
      OneAtom.InAlphabet p R (TwoNames.target a.closed)) :
    AlphabetNegative p R :=
  fromDyadic (fun a => ⟨TwoNames.target a.closed, input a⟩)
    (typeProg (atom 0) (atom 1)) raw_run correct

theorem two_ordinary_neg : AlphabetNegative TwoNames.Two Eq :=
  alphabet_neg (fun _ => TwoNames.input _) NatDyad.ordinary

theorem two_bare_neg : AlphabetNegative TwoNames.Two (fun _ _ => False) :=
  alphabet_neg (fun _ => TwoNames.input _) NatDyad.no_conversion

theorem two_ground_neg :
    AlphabetNegative TwoNames.Two (Eqv TwoNames.equations) :=
  alphabet_neg (fun _ => TwoNames.input _) NatDyad.two_names_ground_iff

theorem two_trees_neg : AlphabetNegative TwoNames.Two TwoNames.tree :=
  alphabet_neg (fun _ => TwoNames.input _) NatDyad.two_names_trees_iff

theorem one_alphabet_neg {i} {R : OneAtom.Relation}
    (correct : ∀ a : NatDyad, a.Valid ↔
      OneAtom.InAlphabet (fun j => j = i) R (TwoNames.one i a.closed)) :
    AlphabetNegative (fun j => j = i) R :=
  fromDyadic
    (fun a => ⟨TwoNames.one i a.closed, TwoNames.one_input _ _⟩)
    (oneProg i) (one_run i) correct

theorem one_ordinary_neg (i : Nat) :
    AlphabetNegative (fun j => j = i) Eq :=
  one_alphabet_neg (NatDyad.one_ordinary i)

theorem one_ground_neg {i E} (bounded : Bounded i E) :
    AlphabetNegative (fun j => j = i) (Eqv E) :=
  one_alphabet_neg (NatDyad.one_ground bounded)

theorem one_tree_neg {i} (d : Regular.Table i) :
    AlphabetNegative (fun j => j = i) (Regular.TreeEq d) :=
  one_alphabet_neg (NatDyad.one_tree d)

/-! ## Joint theory-and-type inputs

The header is arbitrary.  The concrete headers in `Standard.lean` therefore
give ordinary finite encodings of the fixed ground and regular inputs. -/

theorem joint_ground_neg (header : Equations → Tree) :
    NoNegative
      (fun u : Equations × Ty => node (header u.1) (rawCode u.2))
      (fun u => Closed (Eqv u.1) u.2) := by
  let E : Equations := TwoNames.equations
  let i := Recursive.Reduction.cutoff E
  let compiler := pair (const (header E)) (oneProg i)
  have run : ∀ a : NatDyad, Eval compiler (dyCode a)
      (node (header E) (rawCode (TwoNames.one i a.closed))) := by
    intro a
    exact .pair (.const ..) (one_run i a)
  apply fromDyadic (f := fun a => (E, TwoNames.one i a.closed)) compiler run
  exact NatDyad.two_names_any_ground (Recursive.Reduction.bounded E)

theorem joint_trees_neg (header : TableInput → Tree) :
    NoNegative
      (fun u : TableInput × Ty => node (header u.1) (rawCode u.2))
      (fun u => Closed (Regular.TreeEq u.1.2) u.2) := by
  let d : TableInput := ⟨2, TwoNames.table⟩
  let compiler := pair (const (header d)) (oneProg d.1)
  have run : ∀ a : NatDyad, Eval compiler (dyCode a)
      (node (header d) (rawCode (TwoNames.one d.1 a.closed))) := by
    intro a
    exact .pair (.const ..) (one_run d.1 a)
  apply fromDyadic (f := fun a => (d, TwoNames.one d.1 a.closed)) compiler run
  exact NatDyad.two_names_any_tree d.2

theorem joint_inputs_neg :
    (NoNegative
        (fun u : Equations × Ty =>
          node (equationsHeader u.1) (rawCode u.2))
        (fun u => Closed (Eqv u.1) u.2)) ∧
    (NoNegative
        (fun u : TableInput × Ty =>
          node (tableHeader u.1) (rawCode u.2))
        (fun u => Closed (Regular.TreeEq u.1.2) u.2)) :=
  ⟨joint_ground_neg equationsHeader, joint_trees_neg tableHeader⟩

end FrontierResearch.Computability
