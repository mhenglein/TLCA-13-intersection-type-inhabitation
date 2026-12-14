import FrontierResearch.Computability.Standard

/-! Simulation supplies the acceptance equivalence. Finite proves the
    three base cases. These corollaries retain the recursive promises. -/

namespace FrontierResearch.Computability

open Tree Family Family.Closure

theorem fromDyadic {α : Type} {code : α → Tree} {P : α → Prop}
    (f : NatDyad → α) (compiler : Prog)
    (run : ∀ a, Eval compiler (dyCode a) (code (f a)))
    (correct : ∀ a, a.Valid ↔ P (f a)) : NoNegative code P :=
  (dyadic_negative.transfer f compiler run correct).noNegative

open Recursive.Syntax

theorem raw_neg : NoNegative rawCode (Closed Eq) :=
  raw_program.noNegative

theorem extended_ground_neg (s : Rules.Sys) :
    NoNegative (fun t : {A : Ty // Extensions.Legal s A} => rawCode t.val)
     (fun t => (Extensions.Inhab s (Eqv TwoNames.equations)) t.val) :=
  (extended_ground_program s).noNegative

theorem extended_trees_neg (s : Rules.Sys) :
    NoNegative (fun t : {A : Ty // Extensions.Legal s A} => rawCode t.val)
     (fun t => (Extensions.Inhab s TwoNames.tree) t.val) :=
  (extended_trees_program s).noNegative

theorem ground_neg (E : Equations) :
    NoNegative rawCode (Closed (Eqv E)) :=
  (ground_program E).noNegative

theorem regular_neg {i} (d : Regular.Table i) :
    NoNegative rawCode (Closed (Regular.TreeEq d)) :=
  (regular_program d).noNegative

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
  (alphabet_program input correct).noNegative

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
  (one_program i correct).noNegative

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

theorem NoNegativeProgram.parameter {α β : Type} {c : α → Tree} (b : β) (header : β → Tree)
    (P : β → α → Prop) (h : NoNegativeProgram c (P b)) :
    NoNegative (fun u : β × α => node (header u.1) (c u.2)) (fun u => P u.1 u.2) :=
  (h.transfer (fun a => (b,a)) (pair (const (header b)) ident)
    (fun _ => .pair (.const ..) (.ident _)) (fun _ => Iff.rfl)).noNegative

theorem joint_ground_neg (header : Equations → Tree) :
    NoNegative
      (fun u : Equations × Ty => node (header u.1) (rawCode u.2))
      (fun u => Closed (Eqv u.1) u.2) :=
  NoNegativeProgram.parameter TwoNames.equations header
    (fun e => Closed (Eqv e)) (ground_program _)

theorem joint_trees_neg (header : TableInput → Tree) :
    NoNegative
      (fun u : TableInput × Ty => node (header u.1) (rawCode u.2))
      (fun u => Closed (Regular.TreeEq u.1.2) u.2) :=
  NoNegativeProgram.parameter ⟨2,TwoNames.table⟩ header
    (fun d => Closed (Regular.TreeEq d.2)) (regular_program _)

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
