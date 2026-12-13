import FrontierResearch.Computability.Machine

namespace FrontierResearch.Computability

open Tree

/-! ## Small programs and controls

The declarations in this file are deliberately relational.  A program is
still a finite `Tree` code and a successful run is an `Eval` derivation.  The
negative controls below therefore establish absence of a finite derivation;
they do not appeal to a bounded evaluator or to an oracle.
-/

def constLeaf : Prog := const leaf

def successor : Prog := pair (const leaf) ident

def addStep : Prog :=
  compose successor (compose second second)

def addProgram : Prog := structural ident addStep

def searchBody : Prog :=
  ifLeaf ident (const (node leaf leaf))
    (pair (const (node leaf leaf)) second)

def searchToLeaf : Prog := search searchBody

def searchNeverBody : Prog := const (node (node leaf leaf) leaf)

def searchNever : Prog := search searchNeverBody

def boolNot : Prog := ifLeaf ident (const boolNo) (const boolYes)

/-! `D x` is the partial diagonal predicate: it holds exactly when the
encoded program `x` has a finite run on its own code that returns `leaf`. -/
def D (x : Tree) : Prop := Eval x x leaf

def DecidesD (d : Prog) : Prop :=
  ∀ x : Tree,
    (Eval d x boolYes ∧ D x) ∨ (Eval d x boolNo ∧ ¬ D x)

theorem eval_constLeaf (input : Tree) : Eval constLeaf input leaf := by
  exact Eval.const leaf input

theorem eval_successor (n : Nat) :
    Eval successor (numeral n) (numeral (n + 1)) := by
  unfold successor
  apply Eval.pair
  · exact Eval.const leaf (numeral n)
  · exact Eval.ident (numeral n)

theorem eval_addProgram (m n : Nat) :
    Eval addProgram (node (numeral m) (numeral n)) (numeral (m + n)) := by
  induction n with
  | zero =>
      simpa [addProgram, numeral] using
        (Eval.structural_leaf (base := ident) (step := addStep)
          (parameter := numeral m) (output := numeral m)
          (Eval.ident (numeral m)))
  | succ n ih =>
      have hleft :
          Eval addProgram (node (numeral m) leaf) (numeral m) := by
        simpa [addProgram, numeral] using
          (Eval.structural_leaf (base := ident) (step := addStep)
            (parameter := numeral m) (output := numeral m)
            (Eval.ident (numeral m)))
      have hstep :
          Eval addStep
            (node (numeral m) (node (numeral m) (numeral (m + n))))
            (numeral (m + n + 1)) := by
        unfold addStep successor
        apply Eval.compose
        · apply Eval.compose
          · exact Eval.second (numeral m) (node (numeral m) (numeral (m + n)))
          · exact Eval.second (numeral m) (numeral (m + n))
        · apply Eval.pair
          · exact Eval.const leaf (numeral (m + n))
          · exact Eval.ident (numeral (m + n))
      simpa [addProgram, numeral, Nat.add_assoc] using
        (Eval.structural_node (base := ident) (step := addStep)
          (parameter := numeral m) (left := leaf) (right := numeral n)
          (leftOut := numeral m) (rightOut := numeral (m + n))
          (output := numeral (m + n + 1)) hleft ih hstep)

theorem eval_searchBody_done :
    Eval searchBody leaf (node leaf leaf) := by
  unfold searchBody
  apply Eval.ifLeaf_yes
  · exact Eval.ident leaf
  · exact Eval.const (node leaf leaf) leaf

theorem eval_searchBody_more (n : Nat) :
    Eval searchBody (numeral (n + 1))
      (node (node leaf leaf) (numeral n)) := by
  unfold searchBody
  apply Eval.ifLeaf_no (marker := leaf) (tail := numeral n)
  · exact Eval.ident (node leaf (numeral n))
  · apply Eval.pair
    · exact Eval.const (node leaf leaf) (node leaf (numeral n))
    · exact Eval.second leaf (numeral n)

theorem eval_searchToLeaf (n : Nat) :
    Eval searchToLeaf (numeral n) leaf := by
  induction n with
  | zero =>
      unfold searchToLeaf
      exact Eval.search_done eval_searchBody_done
  | succ n ih =>
      unfold searchToLeaf
      exact Eval.search_more (eval_searchBody_more n) ih

theorem no_search_done {program body input output : Tree}
    (hp : program = search body)
    (noDone : ∀ i o : Tree, ¬ Eval body i (node leaf o))
    (h : Eval program input output) : False := by
  revert hp
  induction h with
  | search_done hb =>
      intro hp
      simp [search, instr, numeral] at hp
      cases hp
      exact noDone _ _ hb
  | search_more hb hs ihb ihs =>
      intro hp
      exact ihs hp
  | _ =>
      simp_all [const, ident, first, second, pair, compose, ifLeaf, structural,
        search, universal, instr, numeral]

theorem no_eval_searchNever (input output : Tree) :
    ¬ Eval searchNever input output := by
  intro h
  apply no_search_done (program := searchNever) (body := searchNeverBody) rfl
  · intro i o hb
    have heq := eval_deterministic
      (Eval.const (node (node leaf leaf) leaf) i) hb
    cases heq
  · exact h

theorem eval_boolNot_no : Eval boolNot boolNo leaf := by
  unfold boolNot
  apply Eval.ifLeaf_no (marker := leaf) (tail := leaf)
  · exact Eval.ident boolNo
  · exact Eval.const leaf boolNo

theorem no_eval_boolNot_leaf : ¬ Eval boolNot leaf leaf := by
  intro h
  cases h with
  | ifLeaf_yes ht hy =>
      have heq := eval_deterministic (Eval.const boolNo leaf) hy
      cases heq
  | ifLeaf_no ht hn =>
      have heq := eval_deterministic (Eval.ident leaf) ht
      cases heq
  all_goals
    simp_all [boolNot, const, instr, numeral]

theorem diagonal_not_decidable : ∀ d : Prog, ¬ DecidesD d := by
  intro d hd
  let q : Prog := compose boolNot d
  rcases hd q with hyes | hno
  · have hq : Eval q q leaf := hyes.2
    rcases (eval_compose.mp hq) with ⟨middle, hdq, hnot⟩
    have hmiddle : leaf = middle := by
      simpa [boolYes] using (eval_deterministic hyes.1 hdq)
    cases hmiddle
    exact no_eval_boolNot_leaf hnot
  · have hq : Eval q q leaf := by
      unfold q
      exact Eval.compose hno.1 eval_boolNot_no
    exact hno.2 hq

/-! The parameterised fold reconstructs unary naturals.  This is a concrete
positive control for the `structural` interface and is also a small bridge to
ordinary primitive recursion: `addProgram` computes addition on the paired
unary inputs `node (numeral m) (numeral n)`. -/
theorem eval_rebuild (parameter t : Tree) :
    Eval (structural (const leaf) second) (node parameter t) t := by
  induction t with
  | leaf =>
      exact Eval.structural_leaf (Eval.const leaf parameter)
  | node left right ihLeft ihRight =>
      apply Eval.structural_node ihLeft ihRight
      exact Eval.second parameter (node left right)

theorem universal_replays {program input output : Tree}
    (h : Eval program input output) :
    Eval universal (node program input) output :=
  Eval.universal h

end FrontierResearch.Computability
