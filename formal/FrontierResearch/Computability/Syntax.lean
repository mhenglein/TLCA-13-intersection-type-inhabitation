import FrontierResearch.Computability.Effective

namespace FrontierResearch.Computability
open Tree Family Family.Closure

def widthStep : Prog :=
  let x := second
  let a := left (right x)
  let b := right (right x)
  ifLeaf (left x) (inc (compose (start maximum) (right x)))
    (ifLeaf (right (left x))
      (compose (start maximum) (pair (again a) (again b)))
      (again (right x)))

theorem width_run (A : NatDyad) :
    Eval widthStep (node widthStep (dyCode A)) (numeral A.width) := by
  induction A with
  | rel i j =>
    exact .ifLeaf_yes (Eval.second ..).l
      (Eval.compose (Eval.second ..).r (max_run i j).start).up
  | imp a b ia ib =>
    exact .ifLeaf_no (Eval.second ..).l (.ifLeaf_yes (Eval.second ..).l.r
      (.compose (.pair ((Eval.second ..).r.l.call ia) ((Eval.second ..).r.r.call ib))
        (max_run a.width b.width).start))
  | all a ia =>
    exact .ifLeaf_no (Eval.second ..).l (.ifLeaf_no (Eval.second ..).l.r
      ((Eval.second ..).r.call ia))

def scopedCode : {n : Nat} → Dyad n → Tree
  | _, .rel i j => node leaf (node (numeral i.val) (numeral j.val))
  | _, .imp a b => node (numeral 1) (node (scopedCode a) (scopedCode b))
  | _, .all a => node (numeral 2) (scopedCode a)

theorem embed_code (A : NatDyad) (n d : Nat) (h : A.width ≤ n) :
    scopedCode (A.embed n d h) = dyCode A := by
  induction A generalizing d with
  | rel => rfl
  | imp a b ia ib => simp only [NatDyad.embed,scopedCode,dyCode,ia,ib]
  | all a ia => exact congrArg (node (numeral 2)) (ia (d+1) h)

def closeStep : Prog :=
  let x := second
  ifLeaf (left x) (right x)
    (again (pair (right (left x)) (pair (const (numeral 2)) (right x))))

theorem close_run (n : Nat) (A : Dyad n) :
    Eval closeStep (node closeStep (node (numeral n) (scopedCode A)))
      (scopedCode (NatDyad.close n A)) := by
  induction n with
  | zero => exact .ifLeaf_yes (Eval.second ..).l (Eval.second ..).r
  | succ n ih =>
    exact .ifLeaf_no (Eval.second ..).l
      ((Eval.pair (Eval.second ..).l.r (.pair (.const ..) (Eval.second ..).r)).call (ih (.all A)))

def closing := compose (start closeStep) (pair (start widthStep) ident)

theorem closed_run (A : NatDyad) :
    Eval closing (dyCode A) (scopedCode A.closed) := by
  have h := (close_run A.width (A.embed A.width 0 (Nat.le_refl _))).start
  rw [embed_code] at h
  exact .compose (.pair (width_run A).start (.ident _)) h

def bit : Bool → Tree
  | false => leaf
  | true => node leaf leaf

def exCode : Expr → Tree
  | .var i => node leaf (numeral i)
  | .cap a b => node (numeral 1) (node (exCode a) (exCode b))
  | .cup a b => node (numeral 2) (node (exCode a) (exCode b))

def foCode : Form → Tree
  | .test e => node leaf (exCode e)
  | .gate b a c => node (node leaf (bit b)) (node (foCode a) (foCode c))

def makeVar (p : Prog) := inc p
def makeCap (p q : Prog) := pair (const (numeral 1)) (pair p q)
def makeCup (p q : Prog) := pair (const (numeral 2)) (pair p q)
def testP (p : Prog) := inc p
def gateP (b : Bool) (p q : Prog) := pair (const (node leaf (bit b))) (pair p q)
def negP (p : Prog) := gateP false p p
def conjP (p q : Prog) := negP (gateP false p q)
def impP (p q : Prog) := gateP false p (negP q)
def allP (p : Prog) := gateP true (negP p) (negP p)
def someP (p : Prog) := negP (gateP true p p)

variable {x p q : Tree} {i j n : Nat} {e f : Expr} {a b : Form}

theorem Eval.suc (h : Eval p x (numeral i)) : Eval (inc p) x (numeral (i+1)) := h.up
theorem Eval.v (h : Eval p x (numeral i)) : Eval (makeVar p) x (exCode (.var i)) := h.up
theorem Eval.cap (h : Eval p x (exCode e)) (k : Eval q x (exCode f)) :
    Eval (makeCap p q) x (exCode (.cap e f)) := .pair (.const ..) (.pair h k)
theorem Eval.cup (h : Eval p x (exCode e)) (k : Eval q x (exCode f)) :
    Eval (makeCup p q) x (exCode (.cup e f)) := .pair (.const ..) (.pair h k)
theorem Eval.test (h : Eval p x (exCode e)) : Eval (testP p) x (foCode (.test e)) := h.up
theorem Eval.gate (v : Bool) (h : Eval p x (foCode a)) (k : Eval q x (foCode b)) :
    Eval (gateP v p q) x (foCode (.gate v a b)) := .pair (.const ..) (.pair h k)
theorem Eval.neg (h : Eval p x (foCode a)) :
    Eval (negP p) x (foCode a.neg) := .gate false h h
theorem Eval.conj (h : Eval p x (foCode a)) (k : Eval q x (foCode b)) :
    Eval (conjP p q) x (foCode (a.conj b)) := (h.gate false k).neg
theorem Eval.imp (h : Eval p x (foCode a)) (k : Eval q x (foCode b)) :
    Eval (impP p q) x (foCode (a.imp b)) := h.gate false k.neg
theorem Eval.allF (h : Eval p x (foCode a)) :
    Eval (allP p) x (foCode a.all) := h.neg.gate true h.neg
theorem Eval.someF (h : Eval p x (foCode a)) :
    Eval (someP p) x (foCode a.someVal) := (h.gate true h).neg

def domainP (k : Prog) :=
  let l := makeVar k
  let r := makeVar (inc k)
  let u := makeVar (inc (inc k))
  let g := makeVar (inc (inc (inc k)))
  let z := makeVar (const leaf)
  conjP (negP (testP (makeCup u (makeCap z l))))
    (conjP (negP (testP (makeCup u (makeCap z r))))
      (testP (makeCup g (makeCap z (makeCup l r)))))

theorem Eval.dom (h : Eval p x (numeral n)) :
    Eval (domainP p) x (foCode (Dyad.domain n)) := by
  have z := (Eval.const (numeral 0) x).v
  have u := h.suc.suc.v
  exact (u.cup (z.cap h.v)).test.neg.conj ((u.cup (z.cap h.suc.v)).test.neg.conj
    (h.suc.suc.suc.v.cup (z.cap (h.v.cup h.suc.v))).test)

def transStep : Prog :=
  let k := left second
  let t := right second
  let i := left (right t)
  let j := right (right t)
  ifLeaf (left t)
    (testP (makeCup (makeVar (inc (inc (inc (inc k))))) (makeCup
       (makeCap (makeVar i) (makeVar k)) (makeCap (makeVar j) (makeVar (inc k))))))
    (ifLeaf (right (left t))
      (impP (again (pair k i)) (again (pair k j)))
      (allP (impP (domainP (inc k)) (again (pair (inc k) (right t))))))

theorem trans_run (A : Dyad n) :
    Eval transStep (node transStep (node (numeral n) (scopedCode A)))
      (foCode A.translate) := by
  induction A with
  | @rel n i j =>
    have h := Eval.second transStep (node (numeral n)
      (node leaf (node (numeral i.val) (numeral j.val))))
    exact .ifLeaf_yes h.r.l (h.l.suc.suc.suc.suc.v.cup
      ((h.r.r.l.v.cap h.l.v).cup (h.r.r.r.v.cap h.l.suc.v))).test
  | @imp n a b ia ib =>
    have h := Eval.second transStep (node (numeral n)
      (node (numeral 1) (node (scopedCode a) (scopedCode b))))
    exact .ifLeaf_no h.r.l (.ifLeaf_yes h.r.l.r
      (((h.l.pair h.r.r.l).call ia).imp ((h.l.pair h.r.r.r).call ib)))
  | @all n a ia =>
    have h := Eval.second transStep (node (numeral n) (node (numeral 2) (scopedCode a)))
    exact .ifLeaf_no h.r.l (.ifLeaf_no h.r.l.r
      (h.l.suc.dom.imp ((h.l.suc.pair h.r.r).call ia)).allF)

def counterP :=
  let tr := compose (start transStep) (pair (const leaf) ident)
  let body := conjP (someP (const (foCode (Dyad.domain 1)))) (negP tr)
  someP (someP (someP (someP (someP body))))

theorem counter_run (A : Dyad 0) :
    Eval counterP (scopedCode A) (foCode A.counter) := by
  have h := Eval.compose (Eval.pair (.const ..) (.ident _)) (trans_run A).start
  have d := Eval.const (foCode (Dyad.domain 1)) (scopedCode A)
  exact (d.someF.conj h.neg).someF.someF.someF.someF.someF

end FrontierResearch.Computability
