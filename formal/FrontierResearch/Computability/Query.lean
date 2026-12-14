import FrontierResearch.Computability.Validity
import FrontierResearch.Computability.Syntax

namespace FrontierResearch.Computability
open Family.Closure Tree Horn

/- Code construction in the pure dyadic language. The theory is fixed.
   Only a ground tree, under a changing number of binders, varies. -/
def plusP (n : Nat) (k : Prog) := compose addProgram (pair (litN n) k)
def relP (i j : Prog) := inc (pair i j)
def implyP (a b : Prog) := pair (litN 1) (pair a b)
def quantP (a : Prog) := pair (litN 2) a
def botP := const (dyCode bot)
def bothP (a b : Prog) := implyP (implyP a (implyP b botP)) botP
def existsP (a : Prog) := implyP (quantP (implyP a botP)) botP

variable {p q x : Tree} {i j : Nat} {a b : NatDyad}

theorem number (n : Nat) (x : Tree) : Eval (litN n) x (numeral n) := .const ..
theorem Eval.addN (e : Eval p x (numeral i)) (n : Nat) :
    Eval (plusP n p) x (numeral (n+i)) :=
  .compose (.pair (.const ..) e) (eval_addProgram n i)
theorem Eval.relD (h : Eval p x (numeral i)) (k : Eval q x (numeral j)) :
    Eval (relP p q) x (dyCode (.rel i j)) := (h.pair k).up
theorem Eval.impD (h : Eval p x (dyCode a)) (k : Eval q x (dyCode b)) :
    Eval (implyP p q) x (dyCode (.imp a b)) := .pair (.const ..) (.pair h k)
theorem Eval.quantD (h : Eval p x (dyCode a)) :
    Eval (quantP p) x (dyCode (.all a)) := .pair (.const ..) h
theorem bottom (x : Tree) : Eval botP x (dyCode bot) := .const ..
theorem Eval.con (h : Eval p x (dyCode a)) (k : Eval q x (dyCode b)) :
    Eval (bothP p q) x (dyCode (both a b)) :=
  (h.impD (k.impD (bottom x))).impD (bottom x)
theorem Eval.someD (h : Eval p x (dyCode a)) :
    Eval (existsP p) x (dyCode (someV a)) :=
  (h.impD (bottom x)).quantD.impD (bottom x)

def joinP (k z : Prog) :=
  let root := inc (inc z)
  existsP (existsP (bothP (relP root (litN 1))
    (bothP (relP (litN 1) (inc (inc (plusP 2 k))))
    (bothP (relP (litN 1) (litN 3)) (bothP (relP root (litN 0))
    (bothP (relP (litN 0) (inc (inc (plusP 3 k)))) (relP (litN 0) (litN 2))))))))

theorem Eval.joinD (h : Eval p x (numeral i)) (k : Eval q x (numeral j)) :
    Eval (joinP p q) x (dyCode (linkF i 1 0 j)) := by
  have z := k.suc.suc
  have u := number 1 x
  have v := number 0 x
  exact ((z.relD u).con ((u.relD (h.addN 2).suc.suc).con
    ((u.relD (number 3 x)).con ((z.relD v).con ((v.relD (h.addN 3).suc.suc).con
      (v.relD (number 2 x))))))).someD.someD

def quoteStep : Prog :=
  let k := left (left second)
  let z := right (left second)
  let t := right second
  let kp := inc (inc k)
  let test := relP z (plusP 8 k)
  let child := fun i u => again (pair (pair kp (litN i)) u)
  ifLeaf t (bothP test (relP z (plusP 9 k)))
    (bothP test (existsP (existsP
      (bothP (joinP (inc (inc (plusP 8 k))) (inc (inc z)))
        (bothP (child 1 (left t)) (child 0 (right t)))))))

theorem quote_run (t : Tree) (k z : Nat) :
    Eval quoteStep (node quoteStep (node (node (numeral k) (numeral z)) t))
      (dyCode (patternF k z (ground t))) := by
  induction t generalizing k z with
  | leaf =>
    have h := Eval.second quoteStep (node (node (numeral k) (numeral z)) leaf)
    exact .ifLeaf_yes h.r ((h.l.r.relD (h.l.l.addN 8)).con (h.l.r.relD (h.l.l.addN 9)))
  | node a b ia ib =>
    have h := Eval.second quoteStep (node (node (numeral k) (numeral z)) (node a b))
    have kp := h.l.l.suc.suc
    have l := ((kp.pair (number 1 _)).pair h.r.l).call (ia (k+2) 1)
    have r := ((kp.pair (number 0 _)).pair h.r.r).call (ib (k+2) 0)
    have jn := (h.l.l.addN 8).suc.suc.joinD h.l.r.suc.suc
    exact .ifLeaf_no h.r ((h.l.r.relD (h.l.l.addN 8)).con (jn.con (l.con r)).someD.someD)

def repeatP (n : Nat) (p : Prog) := Nat.repeat quantP n p

theorem Eval.eightD (h : Eval p x (dyCode a)) :
    Eval (repeatP 8 p) x (dyCode (every 8 a)) :=
  h.quantD.quantD.quantD.quantD.quantD.quantD.quantD.quantD

def generate :=
  let t := pair (pair ident ident) (const leaf)
  let body := compose (start quoteStep) (pair (pair (litN 1) (litN 0)) t)
  let goal := repeatP 8 (existsP (bothP body (relP (litN 0) (litN 13))))
  implyP (implyP (implyP (const (dyCode theory)) goal) botP) botP

theorem generate_run (x : Tree) : Eval generate x (dyCode (formula x)) := by
  have t := ((Eval.ident x).pair (.ident x)).pair (.const leaf x)
  have q := (((number 1 x).pair (number 0 x)).pair t).compose
    (quote_run (node (node x x) leaf) 1 0).start
  have g := (q.con ((number 0 x).relD (number 13 x))).someD.eightD
  exact (((Eval.const (dyCode theory) x).impD g).impD (bottom x)).impD (bottom x)

theorem dyadic_negative : NoNegativeProgram dyCode NatDyad.Valid :=
  diagonal_negative.transfer formula generate generate_run Horn.reduction

/-- Classical validity, one binary predicate, implication, universal
    quantification, arbitrary assignments. No theorem parameter. -/
theorem dyadic_hard : Hard dyCode NatDyad.Valid :=
  dyadic_negative.hard

end FrontierResearch.Computability
