namespace FrontierResearch.Computability

/-- The sole data type used by programs, inputs, and outputs. -/
inductive Tree where
  | leaf
  | node (left right : Tree)
deriving Repr

abbrev Prog := Tree

open Tree

/-- Unary natural-number codes used only by the finite instruction tags. -/
def numeral : Nat → Tree
  | 0 => leaf
  | n + 1 => node leaf (numeral n)

def instr (tag payload : Tree) : Prog := node tag payload

def const (value : Tree) : Prog := instr (numeral 0) value
def ident : Prog := instr (numeral 1) leaf
def first : Prog := instr (numeral 2) leaf
def second : Prog := instr (numeral 3) leaf
def pair (left right : Prog) : Prog := node (instr (numeral 4) left) right
def compose (outer inner : Prog) : Prog := node (instr (numeral 5) outer) inner
def ifLeaf (test yes no : Prog) : Prog :=
  node (instr (numeral 6) test) (node yes no)
def structural (base step : Prog) : Prog :=
  node (instr (numeral 7) base) step
def search (body : Prog) : Prog := instr (numeral 8) body

/-- The universal evaluator is itself one finite program code. -/
def universal : Prog := instr (numeral 9) leaf

def boolYes : Tree := leaf
def boolNo : Tree := node leaf leaf

/-- A finite tree program, with one Horn clause per instruction. -/
inductive Eval : Prog → Tree → Tree → Prop where
  | const (value input : Tree) : Eval (const value) input value
  | ident (input : Tree) : Eval ident input input
  | first (left right : Tree) : Eval first (node left right) left
  | second (left right : Tree) : Eval second (node left right) right
  | pair {p q input a b : Tree} :
      Eval p input a → Eval q input b → Eval (pair p q) input (node a b)
  | compose {p q input middle output : Tree} :
      Eval q input middle → Eval p middle output → Eval (compose p q) input output
  | ifLeaf_yes {test yes no input output : Tree} :
      Eval test input leaf → Eval yes input output →
        Eval (ifLeaf test yes no) input output
  | ifLeaf_no {test yes no input marker tail branchOutput : Tree} :
      Eval test input (node marker tail) → Eval no input branchOutput →
        Eval (ifLeaf test yes no) input branchOutput
  | structural_leaf {base step parameter output : Tree} :
      Eval base parameter output →
        Eval (structural base step) (node parameter leaf) output
  | structural_node {base step parameter left right leftOut rightOut output : Tree} :
      Eval (structural base step) (node parameter left) leftOut →
      Eval (structural base step) (node parameter right) rightOut →
      Eval step (node parameter (node leftOut rightOut)) output →
        Eval (structural base step) (node parameter (node left right)) output
  | search_done {body input output : Tree} :
      Eval body input (node leaf output) → Eval (search body) input output
  | search_more {body input marker next state output : Tree} :
      Eval body input (node (node marker next) state) →
      Eval (search body) state output → Eval (search body) input output
  | universal {program input output : Tree} :
      Eval program input output → Eval universal (node program input) output

theorem numeral_succ_ne_leaf (n : Nat) : numeral (n + 1) ≠ leaf := by
  simp [numeral]

theorem numeral_injective : Function.Injective numeral := by
  intro m
  induction m with
  | zero =>
      intro n h
      cases n with
      | zero => rfl
      | succ n =>
          simp only [numeral] at h
          cases h
  | succ m ih =>
      intro n h
      cases n with
      | zero =>
          simp only [numeral] at h
          cases h
      | succ n =>
          simp only [numeral] at h
          injection h with _ h'
          exact congrArg Nat.succ (ih h')

theorem eval_deterministic {program input output output' : Tree}
    (h : Eval program input output) (h' : Eval program input output') : output = output' := by
  induction h generalizing output' with
  | const value input =>
      cases h' <;>
        simp_all [const, ident, first, second, pair, compose, ifLeaf, structural,
          search, universal, instr, numeral]
  | ident input =>
      cases h' <;>
        simp_all [const, ident, first, second, pair, compose, ifLeaf, structural,
          search, universal, instr, numeral]
  | first left right =>
      cases h' <;>
        simp_all [const, ident, first, second, pair, compose, ifLeaf, structural,
          search, universal, instr, numeral]
  | second left right =>
      cases h' <;>
        simp_all [const, ident, first, second, pair, compose, ifLeaf, structural,
          search, universal, instr, numeral]
  | @pair p q input a b hp hq ihp ihq =>
      cases h' with
      | pair hp' hq' =>
          have ha := ihp hp'
          have hb := ihq hq'
          cases ha
          cases hb
          rfl
      all_goals
        simp_all [const, ident, first, second, pair, compose, ifLeaf, structural,
          search, universal, instr, numeral]
  | @compose p q input middle output hp hq ihp ihq =>
      cases h' with
      | compose hp' hq' =>
          have hm := ihp hp'
          cases hm
          exact ihq hq'
      all_goals
        simp_all [const, ident, first, second, pair, compose, ifLeaf, structural,
          search, universal, instr, numeral]
  | @ifLeaf_yes test yes no input output ht hy iht ihy =>
      cases h' with
      | ifLeaf_yes ht' hy' => exact ihy hy'
      | ifLeaf_no ht' hn' =>
          have hc := iht ht'
          cases hc
      all_goals
        simp_all [const, ident, first, second, pair, compose, ifLeaf, structural,
          search, universal, instr, numeral]
  | @ifLeaf_no test yes no input marker tail branchOutput ht hn iht ihn =>
      cases h' with
      | ifLeaf_yes ht' hy' =>
          have hc := iht ht'
          cases hc
      | ifLeaf_no ht' hn' => exact ihn hn'
      all_goals
        simp_all [const, ident, first, second, pair, compose, ifLeaf, structural,
          search, universal, instr, numeral]
  | @structural_leaf base step parameter output hb ihb =>
      cases h' with
      | structural_leaf hb' => exact ihb hb'
      all_goals
        simp_all [const, ident, first, second, pair, compose, ifLeaf, structural,
          search, universal, instr, numeral]
  | @structural_node base step parameter left right leftOut rightOut output hl hr hs ihl ihr ihs =>
      cases h' with
      | structural_node hl' hr' hs' =>
          have hlEq := ihl hl'
          have hrEq := ihr hr'
          cases hlEq
          cases hrEq
          exact ihs hs'
      all_goals
        simp_all [const, ident, first, second, pair, compose, ifLeaf, structural,
          search, universal, instr, numeral]
  | @search_done body input output hb ihb =>
      cases h' with
      | search_done hb' =>
          have heq := ihb hb'
          injection heq with _ hout
      | search_more hb' hs' =>
          have heq := ihb hb'
          simp_all [const, ident, first, second, pair, compose, ifLeaf, structural,
            search, universal, instr, numeral]
      all_goals
        simp_all [const, ident, first, second, pair, compose, ifLeaf, structural,
          search, universal, instr, numeral]
  | @search_more body input marker next state output hb hs ihb ihs =>
      cases h' with
      | search_done hb' =>
          have heq := ihb hb'
          simp_all [const, ident, first, second, pair, compose, ifLeaf, structural,
            search, universal, instr, numeral]
      | search_more hb' hs' =>
          have hbEq := ihb hb'
          injection hbEq with _ hstate
          cases hstate
          exact ihs hs'
      all_goals
        simp_all [const, ident, first, second, pair, compose, ifLeaf, structural,
          search, universal, instr, numeral]
  | @universal program input output hp ihp =>
      cases h' with
      | universal hp' => exact ihp hp'
      all_goals
        simp_all [const, ident, first, second, pair, compose, ifLeaf, structural,
          search, universal, instr, numeral]

theorem eval_compose {p q input output : Tree} :
    Eval (compose p q) input output ↔
      ∃ middle : Tree, Eval q input middle ∧ Eval p middle output := by
  constructor
  · intro h
    cases h with
    | compose hq hp => exact ⟨_, hq, hp⟩
    all_goals
      simp_all [const, ident, first, second, pair, compose, ifLeaf, structural,
        search, universal, instr, numeral]
  · rintro ⟨middle, hq, hp⟩
    exact Eval.compose hq hp

theorem eval_structural_leaf {base step parameter output : Tree} :
    Eval (structural base step) (node parameter leaf) output ↔
      Eval base parameter output := by
  constructor
  · intro h
    cases h with
    | structural_leaf hb => exact hb
    all_goals
      simp_all [const, ident, first, second, pair, compose, ifLeaf, structural,
        search, universal, instr, numeral]
  · intro h
    exact Eval.structural_leaf h

theorem eval_structural_node {base step parameter left right output : Tree} :
    Eval (structural base step) (node parameter (node left right)) output ↔
      ∃ leftOut rightOut : Tree,
        Eval (structural base step) (node parameter left) leftOut ∧
        Eval (structural base step) (node parameter right) rightOut ∧
        Eval step (node parameter (node leftOut rightOut)) output := by
  constructor
  · intro h
    cases h with
    | structural_node hl hr hs => exact ⟨_, _, hl, hr, hs⟩
    all_goals
      simp_all [const, ident, first, second, pair, compose, ifLeaf, structural,
        search, universal, instr, numeral]
  · rintro ⟨leftOut, rightOut, hl, hr, hs⟩
    exact Eval.structural_node hl hr hs

theorem eval_no_conflict {program input output output' : Tree}
    (h : Eval program input output) (h' : Eval program input output') :
    output = output' := eval_deterministic h h'

end FrontierResearch.Computability
