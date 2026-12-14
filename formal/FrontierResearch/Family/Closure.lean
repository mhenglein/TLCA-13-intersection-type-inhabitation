import FrontierResearch.Extensions

/-! Further applications of universal closure to both recursive readings
    and the two-name extensions. The finite cases are in Family.Reduction. -/

namespace FrontierResearch.Family.Closure.NatDyad

theorem two_names_ground_iff (A : NatDyad) :
    NatDyad.Valid A ↔
      OneAtom.InAlphabet TwoNames.Two (Recursive.Syntax.Eqv TwoNames.equations)
        (TwoNames.target (NatDyad.closed A)) := by
  exact (NatDyad.valid_iff_closed A).trans (TwoNames.ground_iff (NatDyad.closed A))

theorem two_names_trees_iff (A : NatDyad) :
    NatDyad.Valid A ↔
      OneAtom.InAlphabet TwoNames.Two TwoNames.tree
        (TwoNames.target (NatDyad.closed A)) := by
  exact (NatDyad.valid_iff_closed A).trans (TwoNames.trees_iff (NatDyad.closed A))

theorem two_names_any_ground {i E} (h : Recursive.Syntax.Bounded i E)
    (A : NatDyad) :
    NatDyad.Valid A ↔
      Recursive.Syntax.Closed (Recursive.Syntax.Eqv E)
        (TwoNames.one i (NatDyad.closed A)) := by
  exact (NatDyad.valid_iff_closed A).trans
    (TwoNames.any_ground h (NatDyad.closed A))

theorem two_names_any_tree {i} (d : Regular.Table i) (A : NatDyad) :
    NatDyad.Valid A ↔
      Recursive.Syntax.Closed (Regular.TreeEq d)
        (TwoNames.one i (NatDyad.closed A)) := by
  exact (NatDyad.valid_iff_closed A).trans
    (TwoNames.any_tree d (NatDyad.closed A))

theorem extensions_ground_iff (s : Rules.Sys) (A : NatDyad) :
    NatDyad.Valid A ↔
      Extensions.Inhab s (Recursive.Syntax.Eqv TwoNames.equations)
        (TwoNames.target (NatDyad.closed A)) := by
  exact (NatDyad.valid_iff_closed A).trans
    (Extensions.ground_iff s (NatDyad.closed A))

theorem extensions_trees_iff (s : Rules.Sys) (A : NatDyad) :
    NatDyad.Valid A ↔
      Extensions.Inhab s TwoNames.tree (TwoNames.target (NatDyad.closed A)) := by
  exact (NatDyad.valid_iff_closed A).trans
    (Extensions.trees_iff s (NatDyad.closed A))

namespace Controls

def holePositive : NatDyad :=
  .imp (.rel 0 2) (.rel 0 2)

def holeNegative : NatDyad := .rel 0 2

def bindingPositive : NatDyad :=
  .all (.imp (.rel 0 1) (.rel 0 1))

def bindingNegative : NatDyad := .all (.rel 0 1)

theorem hole_positive : NatDyad.Valid holePositive := by
  intro V R ρ h
  exact h

theorem hole_closed_positive :
    Dyad.Valid (NatDyad.closed holePositive) :=
  (NatDyad.valid_iff_closed holePositive).mp hole_positive

theorem hole_negative : ¬ NatDyad.Valid holeNegative := by
  intro h
  have e := h Bool (fun _ _ => False) (fun _ => false)
  exact e

theorem hole_closed_negative :
    ¬ Dyad.Valid (NatDyad.closed holeNegative) := by
  intro h
  exact hole_negative ((NatDyad.valid_iff_closed holeNegative).mpr h)

theorem binding_positive : NatDyad.Valid bindingPositive := by
  intro V R ρ x h
  exact h

theorem binding_closed_positive :
    Dyad.Valid (NatDyad.closed bindingPositive) :=
  (NatDyad.valid_iff_closed bindingPositive).mp binding_positive

theorem binding_negative : ¬ NatDyad.Valid bindingNegative := by
  intro h
  have e := h Bool (fun x y => x = true ∧ y = true) (fun _ => false)
  have f := e false
  simp [NatDyad.sat, NatDyad.push] at f

theorem binding_closed_negative :
    ¬ Dyad.Valid (NatDyad.closed bindingNegative) := by
  intro h
  exact binding_negative ((NatDyad.valid_iff_closed bindingNegative).mpr h)

end Controls

end FrontierResearch.Family.Closure.NatDyad
