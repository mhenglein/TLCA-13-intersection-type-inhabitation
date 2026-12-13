import FrontierResearch.Computability.Tape
import FrontierResearch.Computability.Lower

namespace FrontierResearch.Computability
open Tree Family.Closure

/- Compile the machine's initial tape, consuming the serialization in
   prefix order. An accumulating suffix avoids a separate append program. -/
def loadStep : Prog :=
  let t := left second
  let suffix := right second
  ifLeaf t (pair (litN 1) suffix)
    (pair (litN 2) (again (pair (left t) (again (pair (right t) suffix)))))

theorem load_run (x : Tree) (l : List Nat) :
    Eval loadStep (node loadStep (node x (encodeList l)))
      (encodeList ((serialize x).map inputSymbol ++ l)) := by
  induction x generalizing l with
  | leaf => exact .ifLeaf_yes (Eval.second ..).l (.pair (.const ..) (Eval.second ..).r)
  | node a b ia ib =>
    have h := Eval.second loadStep (node (node a b) (encodeList l))
    have k := (h.l.r.pair h.r).call (ib l)
    rw [serialize,List.map_cons,List.map_append,List.cons_append,List.append_assoc]
    exact .ifLeaf_no h.l (.pair (.const ..) ((h.l.l.pair k).call (ia _)))

def loadWord := compose (start loadStep) (pair ident (const leaf))
def inputP := inc (inc loadWord)

theorem load_input (m : TapeMachine) (x : Tree) :
    Eval inputP x (encodeConfiguration (initialConfiguration m (serialize x))) := by
  have r := ((Eval.ident x).pair (.const leaf x)).compose (load_run x []).start
  rw [List.append_nil] at r
  cases x <;> exact r.up.up

/- A comparison with a fixed state or symbol is a finite test. -/
def testNat : Nat → Prog → Prog → Prog → Prog
  | 0, v, a, b => ifLeaf v a b
  | i+1, v, a, b => ifLeaf v b (testNat i (right v) a b)

variable {v a b x y s t : Tree}

theorem leaf_iff (h : Eval v x leaf) :
    Eval (ifLeaf v a b) x y ↔ Eval a x y := by
  refine ⟨?_,.ifLeaf_yes h⟩
  intro e
  cases e with
  | ifLeaf_yes _ e => exact e
  | ifLeaf_no k _ => cases eval_deterministic h k

theorem branch_iff (h : Eval v x (node s t)) :
    Eval (ifLeaf v a b) x y ↔ Eval b x y := by
  refine ⟨?_,.ifLeaf_no h⟩
  intro e
  cases e with
  | ifLeaf_yes k _ => cases eval_deterministic h k
  | ifLeaf_no _ e => exact e

theorem test_iff (i : Nat) {n : Nat} (h : Eval v x (numeral n)) :
    Eval (testNat i v a b) x y ↔ Eval (if n = i then a else b) x y := by
  induction i generalizing v n with
  | zero =>
    cases n with
    | zero => exact leaf_iff h
    | succ n => exact branch_iff h
  | succ i ih =>
    cases n with
    | zero => exact leaf_iff h
    | succ n =>
      rw [testNat,branch_iff h,ih h.r]
      simp

/- The two adjacent lists are stacks. An empty stack supplies a blank. -/
def moveP (blank : Nat) (e : Transition) : Prog :=
  let l := left second
  let r := right (right second)
  let w := litN e.write
  let d := litN blank
  let a := match e.move with
    | .stay => pair l (pair w r)
    | .left => ifLeaf l (pair l (pair d (pair w r)))
        (pair (right l) (pair (left l) (pair w r)))
    | .right => ifLeaf r (pair (pair w l) (pair d r))
        (pair (pair w l) (pair (left r) (right r)))
  pair (litN 1) (pair (litN e.next) a)

def advance (blank : Nat) (e : Transition) (c : Configuration) : Configuration :=
  ⟨e.next,applyMove blank e.move {c.tape with head := e.write}⟩

theorem move_run (d : Nat) (e : Transition) (c : Configuration) :
    Eval (moveP d e) (encodeConfiguration c) (continueTag (advance d e c)) := by
  obtain ⟨s,⟨l,v,r⟩⟩ := c
  obtain ⟨u,i,w,n,dir⟩ := e
  have h := Eval.second (numeral s) (node (encodeList l) (node (numeral v) (encodeList r)))
  cases dir with
  | stay => exact .pair (.const ..) (.pair (.const ..) (h.l.pair (.pair (.const ..) h.r.r)))
  | left =>
    cases l with
    | nil => exact .pair (.const ..) (.pair (.const ..) (.ifLeaf_yes h.l
        (h.l.pair (.pair (.const ..) (.pair (.const ..) h.r.r)))))
    | cons => exact .pair (.const ..) (.pair (.const ..) (.ifLeaf_no h.l
        (h.l.r.pair (h.l.l.pair (.pair (.const ..) h.r.r)))))
  | right =>
    cases r with
    | nil => exact .pair (.const ..) (.pair (.const ..) (.ifLeaf_yes h.r.r
        (.pair (.pair (.const ..) h.l) (.pair (.const ..) h.r.r))))
    | cons => exact .pair (.const ..) (.pair (.const ..) (.ifLeaf_no h.r.r
        (.pair (.pair (.const ..) h.l) (h.r.r.l.pair h.r.r.r))))

def dispatch (d : Nat) : List Transition → Prog
  | [] => searchNever
  | e :: es =>
    let rest := dispatch d es
    testNat e.state first (testNat e.read (left (right second)) (moveP d e) rest) rest

def nextTag (d : Nat) (c : Configuration) (es : List Transition) : Option Tree :=
  (es.find? (fun e => e.state = c.state && e.read = c.tape.head)).map
    (fun e => continueTag (advance d e c))

theorem result_iff {p : Prog} (h : Eval p x y) (z : Tree) :
    Eval p x z ↔ some y = some z := by
  simp only [Option.some.injEq]
  exact ⟨eval_deterministic h, fun e => e ▸ h⟩

theorem dispatch_iff (d : Nat) (c : Configuration) (l : List Transition) (z : Tree) :
    Eval (dispatch d l) (encodeConfiguration c) z ↔ nextTag d c l = some z := by
  induction l with
  | nil => exact ⟨fun h => (no_eval_searchNever _ _ h).elim,fun e => by cases e⟩
  | cons e es ih =>
    have s : Eval first (encodeConfiguration c) (numeral c.state) := Eval.first (numeral c.state) (encodeTape c.tape)
    have r : Eval (left (right second)) (encodeConfiguration c) (numeral c.tape.head) :=
      (Eval.second (numeral c.state)
      (node (encodeList c.tape.left) (node (numeral c.tape.head) (encodeList c.tape.right)))).r.l
    rw [dispatch,test_iff _ s]
    by_cases v : c.state = e.state
    · rw [if_pos v,test_iff _ r]
      by_cases u : c.tape.head = e.read
      · rw [if_pos u,result_iff (move_run d e c)]
        simp [nextTag,List.find?,v,u]
      · rw [if_neg u,ih]
        simp [nextTag,List.find?,v,Ne.symm u]
    · rw [if_neg v,ih]
      simp [nextTag,List.find?,Ne.symm v]

def stepP (m : TapeMachine) :=
  testNat m.accept first (const (haltTag .accept))
    (testNat m.reject first (const (haltTag .reject)) (dispatch m.blank m.transitions))

theorem realizes (m : TapeMachine) : RealizesStep m (stepP m) := by
  intro c z
  have s : Eval first (encodeConfiguration c) (numeral c.state) := Eval.first (numeral c.state) (encodeTape c.tape)
  rw [stepP,test_iff _ s,stepOutput]
  by_cases a : c.state = m.accept
  · rw [if_pos a,if_pos a]
    exact result_iff (.const ..) z
  rw [if_neg a,if_neg a,test_iff _ s]
  by_cases b : c.state = m.reject
  · rw [if_pos b,if_pos b]
    exact result_iff (.const ..) z
  rw [if_neg b,if_neg b,dispatch_iff]
  change (lookup m c.state c.tape.head).map (fun e => continueTag (advance m.blank e c)) = some z ↔ _
  unfold step
  cases lookup m c.state c.tape.head <;> rfl

/-- A tape machine only has to halt on the prescribed domain. The two
    halting states are distinct. Input symbols are 1 and 2 and state 0 starts. -/
def NoMachine {α : Type} (code : α → Tree) (P : α → Prop) :=
  ∀ m : TapeMachine, WellFormed m → Deterministic m → m.reject ≠ m.accept →
    ¬ ∀ x, (accepts m (serialize (code x)) ∧ P x) ∨ (rejects m (serialize (code x)) ∧ ¬ P x)

theorem Hard.noMachine {α : Type} {code : α → Tree} {P : α → Prop} (h : Hard code P) :
    NoMachine code P := by
  intro m _wellFormed _deterministic ne dec
  apply h (compose (runner (stepP m)) inputP)
  intro x
  have load := load_input m (code x)
  rcases dec x with a | b
  · exact .inl ⟨.compose load (eval_runner_of_run ne (realizes m) a.1), a.2⟩
  · exact .inr ⟨.compose load (eval_runner_of_run ne (realizes m) b.1), b.2⟩

theorem dyadic_undecidable : NoMachine dyCode NatDyad.Valid := dyadic_hard.noMachine

theorem inhabitation_undecidable :
    NoMachine (tyCode (s := .HL)) Rules.Inhab ∧
    NoMachine (tyCode (s := .CDZ)) Rules.Inhab ∧
    NoMachine (tyCode (s := .DHM)) Rules.Inhab :=
  ⟨hl_hard.noMachine,cdz_hard.noMachine,dhm_hard.noMachine⟩

theorem recursive_undecidable :
    (∀ E, NoMachine rawCode (Recursive.Syntax.Closed (Recursive.Syntax.Eqv E))) ∧
    (∀ {i} (d : Regular.Table i), NoMachine rawCode (Recursive.Syntax.Closed (Regular.TreeEq d))) :=
  ⟨fun E => (ground_hard E).noMachine,fun d => (regular_hard d).noMachine⟩


/-- A machine may also be given the theory as part of the input.
    Fixing any one legal theory takes just a constant program. -/
theorem Hard.parameter {α β : Type} {c : α → Tree} (b : β) (header : β → Tree)
    (P : β → α → Prop) (h : Hard c (P b)) :
    NoMachine (fun u : β × α => node (header u.1) (c u.2)) (fun u => P u.1 u.2) :=
  Hard.noMachine (h.transfer (fun a => (b,a)) (pair (const (header b)) ident)
    (fun _ => .pair (.const ..) (.ident _)) (fun _ => Iff.rfl))

theorem joint_ground (header : Recursive.Syntax.Equations → Tree) :
    NoMachine (fun u : Recursive.Syntax.Equations × Recursive.Syntax.Ty =>
      node (header u.1) (rawCode u.2))
      (fun u => Recursive.Syntax.Closed (Recursive.Syntax.Eqv u.1) u.2) :=
  Hard.parameter TwoNames.equations header
    (fun e => Recursive.Syntax.Closed (Recursive.Syntax.Eqv e)) (ground_hard _)

abbrev TableInput := (i : Nat) × Regular.Table i

theorem joint_trees (header : TableInput → Tree) :
    NoMachine (fun u : TableInput × Recursive.Syntax.Ty => node (header u.1) (rawCode u.2))
      (fun u => Recursive.Syntax.Closed (Regular.TreeEq u.1.2) u.2) :=
  Hard.parameter ⟨2,TwoNames.table⟩ header
    (fun d => Recursive.Syntax.Closed (Regular.TreeEq d.2)) (regular_hard _)


/- Finite concrete headers. A table is observed only at indices below
   its bound. Neither its proof fields nor any other entries are encoded. -/
open Recursive.Syntax

def equationsHeader : Equations → Tree
  | [] => leaf
  | (a,b)::es => node (node (rawCode a) (rawCode b)) (equationsHeader es)

theorem equations_inj : Function.Injective equationsHeader := by
  intro l
  induction l with
  | nil => intro r e; cases r <;> simp [equationsHeader] at *
  | cons p l ih =>
    intro r e
    cases r with
    | nil => cases e
    | cons q r =>
      rcases p with ⟨a,b⟩
      rcases q with ⟨c,d⟩
      simp only [equationsHeader,node.injEq] at e
      rw [raw_inj e.1.1,raw_inj e.1.2,ih e.2]

def rows (f : Nat → Ty) : Nat → Tree
  | 0 => leaf
  | i+1 => node (rawCode (f i)) (rows f i)

def tableHeader (t : TableInput) := node (numeral t.1) (rows t.2.body t.1)

theorem rows_eq (f g : Nat → Ty) (n : Nat) :
    rows f n = rows g n ↔ ∀ i, i < n → f i = g i := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    rw [rows,rows,node.injEq,ih]
    constructor
    · rintro ⟨x,y⟩ i j
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j) with h|rfl
      · exact y _ h
      · exact raw_inj x
    · intro h
      exact ⟨congrArg rawCode (h n (Nat.lt_succ_self _)),
        fun i e => h i (Nat.lt_succ_of_lt e)⟩

theorem header_faithful (d e : TableInput) (h : tableHeader d = tableHeader e) :
    d.1 = e.1 ∧ Regular.TreeEq d.2 = Regular.TreeEq e.2 := by
  rcases d with ⟨i,d⟩
  rcases e with ⟨j,e⟩
  change node (numeral i) (rows d.body i) = node (numeral j) (rows e.body j) at h
  obtain ⟨n,r⟩ := node.inj h
  cases numeral_injective n
  have he : Regular.expose d = Regular.expose e := by
    funext a
    cases a with
    | atom k =>
      by_cases w : k < i
      · simp [Regular.expose,w,(rows_eq _ _ _).mp r k w]
      · simp [Regular.expose,w]
    | _ => rfl
  refine ⟨rfl,?_⟩
  change Regular.TreeEq d = Regular.TreeEq e
  unfold Regular.TreeEq Regular.Bisim
  rw [he]

theorem joint_inputs :
    NoMachine (fun u : Equations × Ty => node (equationsHeader u.1) (rawCode u.2))
      (fun u => Closed (Eqv u.1) u.2) ∧
    NoMachine (fun u : TableInput × Ty => node (tableHeader u.1) (rawCode u.2))
      (fun u => Closed (Regular.TreeEq u.1.2) u.2) :=
  ⟨joint_ground _,joint_trees _⟩

end FrontierResearch.Computability
