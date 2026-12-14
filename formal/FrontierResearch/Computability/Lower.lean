import FrontierResearch.Computability.Finite
import FrontierResearch.Computability.Types

/-! Finite contains the HL, CDZ and DHM bounds. The recursive cases below
    use the same program obstruction for decision and negative recognition. -/

namespace FrontierResearch.Computability
open Family Family.Closure Recursive.Syntax

theorem raw_program : NoNegativeProgram rawCode (Closed Eq) :=
  dyadic_negative.transfer (fun a => TwoNames.target a.closed) (typeProg (atom 0) (atom 1))
    raw_run (fun a => a.valid_iff_closed.trans (TwoNames.raw _))

theorem raw_hard : Hard rawCode (Closed Eq) :=
  raw_program.hard

theorem ground_program (E : Equations) : NoNegativeProgram rawCode (Closed (Eqv E)) :=
  let i := Recursive.Reduction.cutoff E
  dyadic_negative.transfer (fun a => TwoNames.one i a.closed) (oneProg i)
    (one_run i) (NatDyad.two_names_any_ground (Recursive.Reduction.bounded E))

theorem ground_hard (E : Equations) : Hard rawCode (Closed (Eqv E)) :=
  (ground_program E).hard

theorem regular_program {i} (d : Regular.Table i) : NoNegativeProgram rawCode (Closed (Regular.TreeEq d)) :=
  dyadic_negative.transfer (fun a => TwoNames.one i a.closed) (oneProg i)
    (one_run i) (NatDyad.two_names_any_tree d)

theorem regular_hard {i} (d : Regular.Table i) : Hard rawCode (Closed (Regular.TreeEq d)) :=
  (regular_program d).hard

/- The following statements also restrict every intermediate typing. -/
abbrev Alphabet (p : Nat → Prop) (R : OneAtom.Relation) :=
  HardOn rawCode (All p) (OneAtom.InAlphabet p R)

theorem alphabet_program {p : Nat → Prop} {R : OneAtom.Relation}
    (input : ∀ a : NatDyad, All p (TwoNames.target a.closed))
    (correct : ∀ a : NatDyad, a.Valid ↔ OneAtom.InAlphabet p R (TwoNames.target a.closed)) :
    NoNegativeProgram (fun a : {A : Ty // All p A} => rawCode a.val)
      (fun a => OneAtom.InAlphabet p R a.val) :=
  dyadic_negative.transfer (fun a => ⟨TwoNames.target a.closed,input a⟩)
    (typeProg (atom 0) (atom 1)) raw_run correct

theorem two_hard {R} (h : ∀ a : NatDyad, a.Valid ↔ OneAtom.InAlphabet TwoNames.Two R
    (TwoNames.target a.closed)) : Alphabet TwoNames.Two R :=
  (alphabet_program (fun _ => TwoNames.input _) h).hard

theorem two_ordinary : Alphabet TwoNames.Two Eq := two_hard NatDyad.ordinary

theorem two_bare : Alphabet TwoNames.Two (fun _ _ => False) :=
  two_hard NatDyad.no_conversion

theorem two_ground : Alphabet TwoNames.Two (Eqv TwoNames.equations) :=
  two_hard NatDyad.two_names_ground_iff

theorem two_trees : Alphabet TwoNames.Two TwoNames.tree :=
  two_hard NatDyad.two_names_trees_iff

theorem one_program {R} (i : Nat) (h : ∀ a : NatDyad, a.Valid ↔
    OneAtom.InAlphabet (fun j => j = i) R (TwoNames.one i a.closed)) :
    NoNegativeProgram (fun a : {A : Ty // All (fun j => j = i) A} => rawCode a.val)
      (fun a => OneAtom.InAlphabet (fun j => j = i) R a.val) :=
  dyadic_negative.transfer (fun a => ⟨TwoNames.one i a.closed,TwoNames.one_input _ _⟩)
    (oneProg i) (one_run i) h

theorem one_hard {R} (i : Nat) (h : ∀ a : NatDyad, a.Valid ↔
    OneAtom.InAlphabet (fun j => j = i) R (TwoNames.one i a.closed)) :
    Alphabet (fun j => j = i) R :=
  (one_program i h).hard

theorem one_ordinary (i : Nat) : Alphabet (fun j => j = i) Eq :=
  one_hard i (NatDyad.one_ordinary i)

theorem one_ground {i E} (h : Bounded i E) : Alphabet (fun j => j = i) (Eqv E) :=
  one_hard i (NatDyad.one_ground h)

theorem one_tree {i} (d : Regular.Table i) :
    Alphabet (fun j => j = i) (Regular.TreeEq d) :=
  one_hard i (NatDyad.one_tree d)

theorem extended_ground_program (s : Rules.Sys) :
    NoNegativeProgram (fun t : {A : Ty // Extensions.Legal s A} => rawCode t.val)
      (fun t => Extensions.Inhab s (Eqv TwoNames.equations) t.val) :=
  dyadic_negative.transfer (fun a => ⟨TwoNames.target a.closed,Extensions.input s _⟩)
    (typeProg (atom 0) (atom 1)) raw_run (NatDyad.extensions_ground_iff s)

theorem extended_ground (s : Rules.Sys) :
    HardOn rawCode (Extensions.Legal s) (Extensions.Inhab s (Eqv TwoNames.equations)) :=
  (extended_ground_program s).hard

theorem extended_trees_program (s : Rules.Sys) :
    NoNegativeProgram (fun t : {A : Ty // Extensions.Legal s A} => rawCode t.val)
      (fun t => Extensions.Inhab s TwoNames.tree t.val) :=
  dyadic_negative.transfer (fun a => ⟨TwoNames.target a.closed,Extensions.input s _⟩)
    (typeProg (atom 0) (atom 1)) raw_run (NatDyad.extensions_trees_iff s)

theorem extended_trees (s : Rules.Sys) :
    HardOn rawCode (Extensions.Legal s) (Extensions.Inhab s TwoNames.tree) :=
  (extended_trees_program s).hard

end FrontierResearch.Computability
