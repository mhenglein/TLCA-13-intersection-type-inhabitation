import FrontierResearch.Computability.Machine

namespace FrontierResearch.Computability

/-! A one-relation graph interface for the dyadic compiler.

Values are tagged vertices.  A binary tree value has two private helper
vertices.  The helpers point out of the parent in the same direction; their
tags distinguish the left and right child.  A successful evaluation is the
value vertex for the nested tree `(node (node p i) o)` with one accept edge.
The canonical graph is used only for reflection.  The arbitrary-model proof
uses the displayed positive patterns and never assumes functionality.
-/

inductive Tag where
  | leaf
  | value
  | left
  | right
  | accept
deriving Repr, DecidableEq

inductive Node where
  | val (t : Tree)
  | left (parent : Tree)
  | right (parent : Tree)
  | tag (t : Tag)
deriving Repr

open Node

def treePair (R : Node → Node → Prop) (lt rt a b z hl hr : Node) : Prop :=
  R z hl ∧ R hl lt ∧ R hl a ∧ R z hr ∧ R hr rt ∧ R hr b

def isValue (R : Node → Node → Prop) (vt x : Node) : Prop := R x vt

def isLeaf (R : Node → Node → Prop) (lt x : Node) : Prop := R x lt

def accepted (R : Node → Node → Prop) (acceptTag x : Node) : Prop := R x acceptTag

def codeTree (p i o : Tree) : Tree := .node (.node p i) o

/-! The free countermodel. -/

inductive Canonical : Node → Node → Prop where
  | value (t : Tree) : Canonical (.val t) (.tag .value)
  | value_loop (t : Tree) : Canonical (.val t) (.val t)
  | leaf : Canonical (.val .leaf) (.tag .leaf)
  | left_out (a b : Tree) :
      Canonical (.val (.node a b)) (.left (.node a b))
  | left_tag (a b : Tree) :
      Canonical (.left (.node a b)) (.tag .left)
  | left_value (a b : Tree) :
      Canonical (.left (.node a b)) (.val a)
  | right_out (a b : Tree) :
      Canonical (.val (.node a b)) (.right (.node a b))
  | right_tag (a b : Tree) :
      Canonical (.right (.node a b)) (.tag .right)
  | right_value (a b : Tree) :
      Canonical (.right (.node a b)) (.val b)
  | accepted {p i o : Tree} (h : Eval p i o) :
      Canonical (.val (codeTree p i o)) (.tag .accept)

theorem canonical_treePair_inv {a b z hl hr : Node}
    (ha : isValue Canonical (.tag .value) a)
    (hb : isValue Canonical (.tag .value) b)
    (h : treePair Canonical (.tag .left) (.tag .right) a b z hl hr) :
    ∃ x y, a = .val x ∧ b = .val y ∧ z = .val (.node x y) ∧
      hl = .left (.node x y) ∧ hr = .right (.node x y) := by
  cases ha
  cases hb
  rcases h with ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  cases h₁ <;> cases h₂ <;> cases h₃ <;> cases h₄ <;> cases h₅ <;> cases h₆ <;>
    simp_all

theorem canonical_value_inv {x : Node}
    (h : isValue Canonical (.tag .value) x) : ∃ t, x = .val t := by
  cases h with
  | value t => exact ⟨t, rfl⟩

theorem canonical_leaf_inv {x : Node}
    (h : isLeaf Canonical (.tag .leaf) x) : x = .val .leaf := by
  cases h with
  | leaf => rfl

theorem canonical_accept_inv {x : Node}
    (h : accepted Canonical (.tag .accept) x) :
    ∃ p i o, x = .val (codeTree p i o) ∧ Eval p i o := by
  cases h with
  | accepted h => exact ⟨_, _, _, rfl, h⟩

theorem canonical_treePair_exists (a b : Tree) :
    treePair Canonical (.tag .left) (.tag .right)
      (.val a) (.val b) (.val (.node a b))
      (.left (.node a b)) (.right (.node a b)) := by
  exact ⟨.left_out _ _, .left_tag _ _, .left_value _ _,
    .right_out _ _, .right_tag _ _, .right_value _ _⟩

theorem canonical_value (t : Tree) : isValue Canonical (.tag .value) (.val t) :=
  .value _

theorem canonical_value_loop (t : Tree) : Canonical (.val t) (.val t) :=
  .value_loop _

theorem canonical_values_only_loops {a b : Node}
    (ha : isValue Canonical (.tag .value) a)
    (hb : isValue Canonical (.tag .value) b)
    (h : Canonical a b) : a = b := by
  cases ha
  cases hb
  cases h <;> simp_all

theorem canonical_leaf : isLeaf Canonical (.tag .leaf) (.val .leaf) := .leaf

theorem canonical_accepted {p i o : Tree} (h : Eval p i o) :
    accepted Canonical (.tag .accept) (.val (codeTree p i o)) :=
  .accepted h

end FrontierResearch.Computability
