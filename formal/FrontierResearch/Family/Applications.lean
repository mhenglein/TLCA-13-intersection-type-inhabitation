import FrontierResearch.Family.Closure

namespace FrontierResearch.Family.Closure.NatDyad

open Recursive.Syntax

/-- The direct unrestricted dyadic lower bound for Curry D. -/
theorem ordinary (A : NatDyad) :
    A.Valid ↔ OneAtom.InAlphabet TwoNames.Two Eq (TwoNames.target A.closed) :=
  A.valid_iff_closed.trans (TwoNames.ordinary _)

theorem no_conversion (A : NatDyad) :
    A.Valid ↔ OneAtom.InAlphabet TwoNames.Two (fun _ _ => False) (TwoNames.target A.closed) :=
  A.valid_iff_closed.trans (TwoNames.no_conversion _)

/-- One unused label suffices even with the same restriction on
    intermediate typing judgments. -/
theorem one_ordinary (i : Nat) (A : NatDyad) :
    A.Valid ↔ OneAtom.InAlphabet (fun j => j = i) Eq (TwoNames.one i A.closed) :=
  A.valid_iff_closed.trans (TwoNames.one_ordinary i _)

theorem one_ground {i E} (h : Bounded i E) (A : NatDyad) :
    A.Valid ↔ OneAtom.InAlphabet (fun j => j = i) (Eqv E) (TwoNames.one i A.closed) :=
  A.valid_iff_closed.trans (TwoNames.one_ground h _)

theorem one_tree {i} (d : Regular.Table i) (A : NatDyad) :
    A.Valid ↔ OneAtom.InAlphabet (fun j => j = i) (Regular.TreeEq d) (TwoNames.one i A.closed) :=
  A.valid_iff_closed.trans (TwoNames.one_tree d _)

end FrontierResearch.Family.Closure.NatDyad
