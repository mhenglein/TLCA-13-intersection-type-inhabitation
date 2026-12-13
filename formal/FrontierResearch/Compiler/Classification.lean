import FrontierResearch.Compiler.Compile

namespace FrontierResearch.Compiler
open Computability Recursive.Syntax Family
open Recognition
variable {s : Rules.Sys} {k : Tree} {L H : Theory} {p : Nat → Prop} {R : OneAtom.Relation}

def Positive {α : Type} (code : α → Tree) (P : α → Prop) :=
  ∃ m : TapeMachine, ValidMachine m ∧ ∀ x, accepts m (serialize (code x)) ↔ P x

/-- Identical type of inputs, serialization, tape semantics and predicate
    on both sides. Even a partial negative recognizer is impossible. -/
def OneSided {α : Type} (code : α → Tree) (P : α → Prop) :=
  Positive code P ∧ NoNegative code P

theorem all_positive (s : Rules.Sys) :
    Positive (tyCode (s := s)) Rules.Inhab ∧ Positive (tyCode (s := s)) Plain :=
  ⟨⟨_,compile_ok _ .full,compile_full⟩,⟨_,compile_ok _ .bare,compile_bare⟩⟩

theorem full (z : Kit s) : OneSided (tyCode (s := s)) Rules.Inhab :=
  ⟨(all_positive s).1,full_neg z⟩

abbrev Narrow (s : Rules.Sys) := {a : Rules.Ty s // ∃ c, a = .arr c .w ∧ Shape c}

theorem narrow (z : Kit s) :
    OneSided (fun a : Narrow s => tyCode a.val) (fun a => Rules.Inhab a.val) ∧
    OneSided (fun a : Narrow s => tyCode a.val) (fun a => Plain a.val) :=
  ⟨⟨⟨_,compile_ok s .full,fun a => compile_full a.val⟩,restricted_neg z⟩,
   ⟨⟨_,compile_ok s .bare,fun a => compile_bare a.val⟩,bare_neg z⟩⟩

theorem unrestricted (r : Implements H k R) (c : Curry.Conversion R)
    (neg : NoNegative rawCode (Closed R)) : OneSided rawCode (Closed R) :=
  ⟨⟨_,fixed_ok (curry allTypes H) k,fun a =>
      (curry_search all_present r c a).trans (Curry.run_all c a)⟩,neg⟩

theorem ordinary_D : OneSided rawCode (Closed Eq) := unrestricted ordinary Curry.equality raw_neg

theorem fixed_ground (E : Equations) : OneSided rawCode (Closed (Eqv E)) :=
  unrestricted (ground E) (Curry.ground E) (ground_neg E)

theorem fixed_table {i} (d : Regular.Table i) : OneSided rawCode (Closed (Regular.TreeEq d)) :=
  unrestricted (Tables.unfolding d) (Curry.unfolding d) (regular_neg d)

theorem joint_ground :
    OneSided (fun u : Equations × Ty => Tree.node (equationsHeader u.1) (rawCode u.2))
      (fun u => Closed (Eqv u.1) u.2) :=
  ⟨⟨groundMachine,joint_ok _,fun u =>
    (ground_search u.1 u.2).trans (Curry.ground_iff u.1 u.2)⟩,joint_inputs_neg.1⟩

theorem joint_table :
    OneSided (fun u : TableInput × Ty => Tree.node (tableHeader u.1) (rawCode u.2))
      (fun u => Closed (Regular.TreeEq u.1.2) u.2) :=
  ⟨⟨treeMachine,joint_ok _,fun u =>
    (tree_search u.1 u.2).trans (Curry.unfolding_iff u.1.2 u.2)⟩,joint_inputs_neg.2⟩

abbrev Over (p : Nat → Prop) (R : OneAtom.Relation) :=
  OneSided (fun a : {a : Ty // All p a} => rawCode a.val)
    (fun a => OneAtom.InAlphabet p R a.val)

theorem over (l : Presents p L) (r : Implements H k R) (neg : AlphabetNegative p R) :
    Over p R :=
  ⟨⟨_,fixed_ok (curry L H) k,fun a => (fixed_iff ..).trans (curry_iff l r a.val)⟩,neg⟩

theorem two :
    Over TwoNames.Two Eq ∧ Over TwoNames.Two (fun _ _ => False) ∧
    Over TwoNames.Two (Eqv TwoNames.equations) ∧ Over TwoNames.Two TwoNames.tree :=
  ⟨over two_present ordinary two_ordinary_neg,over two_present noConversion two_bare_neg,
   over two_present (ground _) two_ground_neg,
   over two_present (Tables.unfolding _) two_trees_neg⟩

theorem one (i : Nat) : Over (fun j => j = i) Eq :=
  over (single_present i) ordinary (one_ordinary_neg i)

theorem one_ground {i E} (h : Bounded i E) : Over (fun j => j = i) (Eqv E) :=
  over (single_present i) (ground E) (one_ground_neg h)

theorem one_table {i} (d : Regular.Table i) : Over (fun j => j = i) (Regular.TreeEq d) :=
  over (single_present i) (Tables.unfolding d) (one_tree_neg d)

abbrev Enlarged (s : Rules.Sys) (R : OneAtom.Relation) :=
  OneSided (fun a : {a : Ty // Extensions.Legal s a} => rawCode a.val)
    (fun a => Extensions.Inhab s R a.val)

theorem extensions (s : Rules.Sys) :
    Enlarged s (Eqv TwoNames.equations) ∧ Enlarged s TwoNames.tree :=
  ⟨⟨⟨_,fixed_ok (extension s groundRules) (equationsHeader TwoNames.equations),
       fun _ => (fixed_iff ..).trans (extension_iff s (ground _) _)⟩,extended_ground_neg s⟩,
   ⟨⟨_,fixed_ok (extension s Tables.rules) (Tables.key TwoNames.table),
       fun _ => (fixed_iff ..).trans (extension_iff s (Tables.unfolding _) _)⟩,extended_trees_neg s⟩⟩

end FrontierResearch.Compiler
