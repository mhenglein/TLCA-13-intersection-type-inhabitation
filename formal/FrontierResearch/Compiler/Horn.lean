import FrontierResearch.Compiler.Stacks

namespace FrontierResearch.Compiler
open Computability

/-- A first-order pattern over the public binary trees. -/
inductive Pat where
  | leaf
  | node (x y : Pat)
  | var (i : Nat)
deriving Repr, DecidableEq

def Pat.eval (v : Nat → Tree) : Pat → Tree
  | .leaf => .leaf
  | .node x y => .node (x.eval v) (y.eval v)
  | .var i => v i

structure Clause where
  head : Pat
  pre : List Pat
deriving Repr, DecidableEq

abbrev Theory := List Clause

/-- Finite proofs, with one ground substitution per use of a rule. -/
inductive Prov (L : Theory) : Tree → Prop where
  | step (r : Clause) (v : Nat → Tree) (hr : r ∈ L)
      (hs : ∀ t ∈ r.pre, Prov L (t.eval v)) : Prov L (r.head.eval v)

end FrontierResearch.Compiler
