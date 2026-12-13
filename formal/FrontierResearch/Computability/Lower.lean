import FrontierResearch.Computability.Query
import FrontierResearch.Computability.Types

namespace FrontierResearch.Computability
open Family Family.Closure Recursive.Syntax

/-- Restrict the decision problem itself. Nothing is required of a
    checker on inputs outside the indicated syntax. -/
abbrev HardOn {α : Type} (code : α → Tree) (allowed P : α → Prop) :=
  Hard (fun x : Subtype allowed => code x.val) (fun x => P x.val)

theorem closed_hard : Hard (fun a : Dyad 0 => scopedCode a) Dyad.Valid :=
  dyadic_hard.transfer NatDyad.closed closing closed_run NatDyad.valid_iff_closed

theorem family_hard {s : Rules.Sys} (z : Kit s) :
    Hard (tyCode (s := s)) Rules.Inhab :=
  dyadic_hard.transfer (fun a => problem z a.closed) (typeProg (atom 0) (atom 1))
    (family_run z) (NatDyad.family_iff z)

theorem restricted_hard {s : Rules.Sys} (z : Kit s) :
    HardOn (tyCode (s := s)) (fun t => ∃ c, t = .arr c .w ∧ Shape c) Rules.Inhab :=
  dyadic_hard.transfer (fun a => ⟨problem z a.closed,restricted z a.closed⟩)
    (typeProg (atom 0) (atom 1)) (family_run z) (NatDyad.family_iff z)

theorem hl_hard : Hard (tyCode (s := .HL)) Rules.Inhab := family_hard hl
theorem cdz_hard : Hard (tyCode (s := .CDZ)) Rules.Inhab := family_hard cdz
theorem dhm_hard : Hard (tyCode (s := .DHM)) Rules.Inhab := family_hard dhm

theorem raw_hard : Hard rawCode (Closed Eq) :=
  dyadic_hard.transfer (fun a => TwoNames.target a.closed) (typeProg (atom 0) (atom 1))
    raw_run (fun a => a.valid_iff_closed.trans (TwoNames.raw _))

theorem ground_hard (E : Equations) : Hard rawCode (Closed (Eqv E)) :=
  let i := Recursive.Reduction.cutoff E
  dyadic_hard.transfer (fun a => TwoNames.one i a.closed) (oneProg i)
    (one_run i) (NatDyad.two_names_any_ground (Recursive.Reduction.bounded E))

theorem regular_hard {i} (d : Regular.Table i) : Hard rawCode (Closed (Regular.TreeEq d)) :=
  dyadic_hard.transfer (fun a => TwoNames.one i a.closed) (oneProg i)
    (one_run i) (NatDyad.two_names_any_tree d)

/- The following statements also restrict every intermediate typing. -/
abbrev Alphabet (p : Nat → Prop) (R : OneAtom.Relation) :=
  HardOn rawCode (All p) (OneAtom.InAlphabet p R)

theorem two_hard {R} (h : ∀ a : NatDyad, a.Valid ↔ OneAtom.InAlphabet TwoNames.Two R
    (TwoNames.target a.closed)) : Alphabet TwoNames.Two R :=
  dyadic_hard.transfer (fun a => ⟨TwoNames.target a.closed,TwoNames.input _⟩)
    (typeProg (atom 0) (atom 1)) raw_run h

theorem two_ordinary : Alphabet TwoNames.Two Eq := two_hard NatDyad.ordinary

theorem two_bare : Alphabet TwoNames.Two (fun _ _ => False) :=
  two_hard NatDyad.no_conversion

theorem two_ground : Alphabet TwoNames.Two (Eqv TwoNames.equations) :=
  two_hard NatDyad.two_names_ground_iff

theorem two_trees : Alphabet TwoNames.Two TwoNames.tree :=
  two_hard NatDyad.two_names_trees_iff

theorem one_hard {R} (i : Nat) (h : ∀ a : NatDyad, a.Valid ↔
    OneAtom.InAlphabet (fun j => j = i) R (TwoNames.one i a.closed)) :
    Alphabet (fun j => j = i) R :=
  dyadic_hard.transfer (fun a => ⟨TwoNames.one i a.closed,TwoNames.one_input _ _⟩)
    (oneProg i) (one_run i) h

theorem one_ordinary (i : Nat) : Alphabet (fun j => j = i) Eq :=
  one_hard i (NatDyad.one_ordinary i)

theorem one_ground {i E} (h : Bounded i E) : Alphabet (fun j => j = i) (Eqv E) :=
  one_hard i (NatDyad.one_ground h)

theorem one_tree {i} (d : Regular.Table i) :
    Alphabet (fun j => j = i) (Regular.TreeEq d) :=
  one_hard i (NatDyad.one_tree d)

theorem extended_ground (s : Rules.Sys) :
    HardOn rawCode (Extensions.Legal s) (Extensions.Inhab s (Eqv TwoNames.equations)) :=
  dyadic_hard.transfer (fun a => ⟨TwoNames.target a.closed,Extensions.input s _⟩)
    (typeProg (atom 0) (atom 1)) raw_run (NatDyad.extensions_ground_iff s)

theorem extended_trees (s : Rules.Sys) :
    HardOn rawCode (Extensions.Legal s) (Extensions.Inhab s TwoNames.tree) :=
  dyadic_hard.transfer (fun a => ⟨TwoNames.target a.closed,Extensions.input s _⟩)
    (typeProg (atom 0) (atom 1)) raw_run (NatDyad.extensions_trees_iff s)

end FrontierResearch.Computability
