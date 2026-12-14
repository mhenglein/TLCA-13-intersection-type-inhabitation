import FrontierResearch

/- This file is a consumer of the public library. Keep the propositions
   independent of the aliases for inhabitation, validity and decision.
   Direct applications deliberately leave no slots for extra hypotheses. -/
namespace Contracts
open FrontierResearch Computability Family Family.Closure
universe u

private def Closed {s : Rules.Sys} (A : Rules.Ty s) : Prop :=
  ∃ m, Rules.Scoped 0 m ∧ Rules.Has [] m A

example : ∀ A : Rules.Ty .HR, Closed A := HR.hr_all
example : ∀ A : Rules.Ty .Sc, Tarski.sc A = true ↔ Closed A := Tarski.sc_iff
example : ∀ s : Rules.Sys, Closed (.w : Rules.Ty s) ↔ s = .HR := omega_iff

-- The Boolean quantifier includes the singleton. The guard is in the formula.
open Boolean in
example : ∀ p : FirstOrder.Formula 0, Tarski.valid p = true ↔
    ∀ B : BA.{u}, FirstOrder.Formula.Holds B Fin.elim0 p :=
  Tarski.valid_iff.{u}

open Boolean in
example : ∀ A : Rules.Ty .Sc, Closed A ↔ ∀ B : BA.{u},
    FirstOrder.Formula.Holds B Fin.elim0
      (FirstOrder.guard (FirstOrder.compile (sentence A))) :=
  first_order_reduction.{u}

-- Free slots range over *all* assignments. Closed graph domains are nonempty.
example : ∀ A : NatDyad,
    (∀ (V : Type u) (R : V → V → Prop) (ρ : Nat → V), A.sat R ρ) ↔
    ∀ (W : Type) (_ : Nonempty W) (R : W → W → Prop), A.closed.sat R Fin.elim0 :=
  NatDyad.any_closed.{u}

private def Impossible {α : Type} (code : α → Tree) (P : α → Prop) :=
  ∀ m : TapeMachine, WellFormed m → Deterministic m → m.reject ≠ m.accept →
    ¬ ∀ a, (accepts m (serialize (code a)) ∧ P a) ∨ (rejects m (serialize (code a)) ∧ ¬ P a)

example : Impossible dyCode (fun A => ∀ (V : Type) (R : V → V → Prop) (ρ : Nat → V),
    A.sat R ρ) := dyadic_undecidable

example : Impossible (tyCode (s := .HL)) Closed ∧
    Impossible (tyCode (s := .CDZ)) Closed ∧
    Impossible (tyCode (s := .DHM)) Closed := inhabitation_undecidable

open Recursive.Syntax

private def Curry (R : Ty → Ty → Prop) (A : Ty) : Prop :=
  ∃ t, Rules.Scoped 0 t ∧ Der R [] t A

example : (∀ E : Equations, Impossible rawCode (Curry (Eqv E))) ∧
    (∀ {i} (d : Regular.Table i), Impossible rawCode (Curry (Regular.TreeEq d))) :=
  recursive_undecidable

example :
    Impossible (fun x : Equations × Ty => Tree.node (equationsHeader x.1) (rawCode x.2))
      (fun x => Curry (Eqv x.1) x.2) ∧
    Impossible (fun x : ((i : Nat) × Regular.Table i) × Ty =>
      Tree.node (tableHeader x.1) (rawCode x.2))
      (fun x => Curry (Regular.TreeEq x.1.2) x.2) := joint_inputs

-- Visits every closed subject. Returning the first one is a weaker guarantee.
example : ∀ {s} (A : Rules.Ty s) (m : Rules.Tm),
    (∃ n, Recognition.attempt .full A n = some m) ↔
      Rules.Scoped 0 m ∧ Rules.Has [] m A :=
  fun A => Recognition.attempts_iff .full A

example : ∀ {s} (A : Rules.Ty s),
    (∃ m, Recognition.search .full A = some m) ↔ Closed A :=
  fun A => Recognition.search_iff A

private def PlainClosed {s} (A : Rules.Ty s) :=
  ∃ m, Rules.Scoped 0 m ∧ Bare [] m A

example : ∀ {s} (A : Rules.Ty s),
    (∃ m, Recognition.search .bare A = some m) ↔ PlainClosed A :=
  fun A => Recognition.bare_search_iff A

private def NoComplement {α : Type} (code : α → Tree) (P : α → Prop) :=
  ¬ ∃ m : TapeMachine, m.reject ≠ m.accept ∧
    ∀ a, accepts m (serialize (code a)) ↔ ¬ P a

example : NoComplement (tyCode (s := .HL)) Closed := full_neg hl
example : NoComplement (tyCode (s := .CDZ)) Closed := full_neg cdz
example : NoComplement (tyCode (s := .DHM)) Closed := full_neg dhm

private abbrev Domain (s : Rules.Sys) := {A : Rules.Ty s // ∃ c, A = .arr c .w ∧ Shape c}

example {s} (z : Kit s) :
    NoComplement (fun A : Domain s => tyCode A.val) (fun A => Closed A.val) :=
  restricted_neg z

example {s} (z : Kit s) :
    NoComplement (fun A : Domain s => tyCode A.val) (fun A => PlainClosed A.val) :=
  bare_neg z

-- One tree and one six-rule witness on the dyadic image.
example (A : NatDyad) {s t} (z : Kit s) (y : Kit t) :
    tyCode (problem z A.closed) = tyCode (problem y A.closed) :=
  family_code z y A

example (B : Dyad 0) :
    (∀ (V : Type) (_ : Nonempty V) (R : V → V → Prop), B.sat R Fin.elim0) ↔
    ∃ m, Rules.Scoped 0 m ∧ ∀ {s} (z : Kit s), Bare [] m (problem z B) :=
  common_witness B

example {s} (z : Kit s) :
    Impossible (fun A : Domain s => tyCode A.val) (fun A => Closed A.val) :=
  restricted_undecidable z

example : ∃ m : TapeMachine, (WellFormed m ∧ Deterministic m ∧ m.reject ≠ m.accept) ∧
    ∀ (A : NatDyad) {s} (z : Kit s),
      accepts m (serialize (tyCode (problem hl A.closed))) ↔ Closed (problem z A.closed) :=
  Compiler.common_machine

-- Read the fixed types independently of the definitions in Synchronized.
section
open Rules.Ty
private def baseType : Rules.Ty .HL :=
  meet (phi hl.p) (meet (arr w w) (meet (arr w (phi hl.p)) (arr (phi hl.p) (phi hl.p))))
private def two (X : Rules.Ty .HL) := arr X (arr X w)
private def extraType := meet baseType
  (meet (arr (two (phi hl.p)) w) (arr (two w) (phi hl.p)))

example (A : Form) :
    (Closed (target dhm A) ↔ PlainClosed (arr baseType (target hl A))) ∧
    (Closed (target hl A) ↔ PlainClosed (arr extraType (target hl A))) ∧
    (Closed (target cdz A) ↔ PlainClosed (arr extraType (target hl A))) :=
  ⟨Synchronized.fixed_iff dhm A,Synchronized.fixed_iff hl A,Synchronized.fixed_iff cdz A⟩

example (A : Form) : Closed (target dhm A) ↔
    ∃ m, Rules.Scoped 0 m ∧ Rules.Has [] m (target hl A) ∧
      Rules.Has [] m (target cdz A) ∧ Rules.Has [] m (target dhm A) := by
  constructor
  · intro h
    obtain ⟨m,c,d⟩ := (Synchronized.common A).mp h
    exact ⟨m,c,d hl,d cdz,d dhm⟩
  · rintro ⟨m,c,_,_,h⟩
    exact ⟨m,c,h⟩

-- Identical public trees at different system indices, including the two separators.
example {s} (z : Kit s) :
    tyCode (target z Boundary.exampleForm) = tyCode (target hl Boundary.exampleForm) ∧
    tyCode (Reverse.query z) = tyCode (Reverse.query hl) := ⟨rfl,rfl⟩

example {s} (z : Kit s) :
    (∃ c, target z Boundary.exampleForm = arr c w ∧ Shape c) ∧
    (∃ c, Reverse.query z = arr c w ∧ Shape c) :=
  ⟨Boundary.shape z,Reverse.shape z⟩

example : Closed (target hl Boundary.exampleForm) ∧ Closed (target cdz Boundary.exampleForm) ∧
    ¬ Closed (target dhm Boundary.exampleForm) := Boundary.separation

example : Closed (Reverse.query dhm) ∧ ¬ Closed (Reverse.query hl) ∧ ¬ Closed (Reverse.query cdz) :=
  Reverse.separation

example {s} (z : Kit s) :
    Closed (target z Family.Controls.testBoth) ∧ ¬ PlainClosed (target z Family.Controls.testBoth) :=
  ⟨Family.Controls.worked_closed z,Family.Controls.worked_not_plain z⟩
end

open Recognition.Curry

example : ∀ E : Equations, ∀ A : Ty,
    (∃ m, run (fun _ => True) (ground E) A = some m) ↔ Curry (Eqv E) A :=
  ground_iff

example : ∀ {i} (d : Regular.Table i) (A : Ty),
    (∃ m, run (fun _ => True) (unfolding d) A = some m) ↔ Curry (Regular.TreeEq d) A :=
  unfolding_iff

example : NoComplement rawCode (Curry Eq) := raw_neg
example : ∀ E : Equations, NoComplement rawCode (Curry (Eqv E)) := ground_neg
example : ∀ {i} (d : Regular.Table i),
    NoComplement rawCode (Curry (Regular.TreeEq d)) := regular_neg

example :
    NoComplement (fun x : Equations × Ty => Tree.node (equationsHeader x.1) (rawCode x.2))
      (fun x => Curry (Eqv x.1) x.2) ∧
    NoComplement (fun x : ((i : Nat) × Regular.Table i) × Ty =>
      Tree.node (tableHeader x.1) (rawCode x.2))
      (fun x => Curry (Regular.TreeEq x.1.2) x.2) := joint_inputs_neg

-- Check ordered labelled unfoldings, including the full quantifier over relations.
example : ∀ {i} (d : Regular.Table i) (A B : Ty),
    Recognition.RecursiveRegular.equal d A B = true ↔
      ∃ R, (∀ X Y, R X Y → Regular.Layer R (Regular.expose d X) (Regular.expose d Y)) ∧ R A B :=
  fun d => Recognition.RecursiveRegular.equal_iff d

example (p : Nat → Prop) [DecidablePred p] {R} (c : Conversion R) (A : Ty) :
    (∃ m, run p c A = some m) ↔ ∃ m, Rules.Scoped 0 m ∧ OneAtom.Local p R [] m A :=
  run_iff c A

private def Extended (s : Rules.Sys) (R : OneAtom.Relation) (A : Ty) :=
  ∃ m, Rules.Scoped 0 m ∧ Extensions.Has s R [] m A

example (s : Rules.Sys) (A : Ty) :
    (∃ m, Recognition.Extended.run s (ground TwoNames.equations) A = some m) ↔
      Extended s (Eqv TwoNames.equations) A :=
  Recognition.Extended.run_iff s _ A

example (s : Rules.Sys) (A : Ty) :
    (∃ m, Recognition.Extended.run s (unfolding TwoNames.table) A = some m) ↔
      Extended s TwoNames.tree A :=
  Recognition.Extended.run_iff s _ A

example (s : Rules.Sys) :
    NoComplement (fun t : {A : Ty // Extensions.Legal s A} => rawCode t.val)
      (fun t => Extended s (Eqv TwoNames.equations) t.val) := extended_ground_neg s

example (s : Rules.Sys) :
    NoComplement (fun t : {A : Ty // Extensions.Legal s A} => rawCode t.val)
      (fun t => Extended s TwoNames.tree t.val) := extended_trees_neg s

-- One tape model for both directions. The tape is initialized directly
-- with the indicated word. None of these statements takes an oracle.
private def Both {α : Type} (code : α → Tree) (P : α → Prop) :=
  (∃ m : TapeMachine, WellFormed m ∧ Deterministic m ∧ m.reject ≠ m.accept ∧
      ∀ x, accepts m (serialize (code x)) ↔ P x) ∧ NoComplement code P

private theorem expose {α} {code : α → Tree} {P : α → Prop}
    (h : Compiler.OneSided code P) : Both code P := by
  obtain ⟨⟨m,⟨a,b,c⟩,e⟩,neg⟩ := h
  exact ⟨⟨m,a,b,c,e⟩,neg⟩

example (p : List Compiler.Instr) (w : List Bool) :
    accepts (Compiler.machine p) w ↔ Compiler.Stops p 0 (Compiler.init w) :=
  Compiler.machine_iff p w

example (L : List Compiler.Clause) (x : Tree) :
    accepts (Compiler.machine (Compiler.engine L)) (serialize x) ↔ Compiler.Prov L x :=
  (Compiler.machine_iff ..).trans (Compiler.engine_iff L x)

example (s : Rules.Sys) (k : Recognition.Mode) :
    let m := Compiler.compile s k
    (WellFormed m ∧ Deterministic m ∧ m.reject ≠ m.accept) ∧
      ∀ a : Rules.Ty s, accepts m (serialize (tyCode a)) ↔ ∃ t, Recognition.search k a = some t :=
  ⟨Compiler.compile_ok s k,Compiler.compile_iff k⟩

example : Both (tyCode (s := .HL)) Closed ∧ Both (tyCode (s := .CDZ)) Closed ∧
    Both (tyCode (s := .DHM)) Closed :=
  ⟨expose (Compiler.full hl),expose (Compiler.full cdz),expose (Compiler.full dhm)⟩

example {s} (z : Kit s) :
    Both (fun a : Domain s => tyCode a.val) (fun a => Closed a.val) ∧
    Both (fun a : Domain s => tyCode a.val) (fun a => PlainClosed a.val) :=
  ⟨expose (Compiler.narrow z).1,expose (Compiler.narrow z).2⟩

example : Both rawCode (Curry Eq) := expose Compiler.ordinary_D
example (E : Equations) : Both rawCode (Curry (Eqv E)) := expose (Compiler.fixed_ground E)
example {i} (d : Regular.Table i) : Both rawCode (Curry (Regular.TreeEq d)) :=
  expose (Compiler.fixed_table d)

example : Both (fun x : Equations × Ty => Tree.node (equationsHeader x.1) (rawCode x.2))
    (fun x => Curry (Eqv x.1) x.2) := expose Compiler.joint_ground

example : Both (fun x : ((i : Nat) × Regular.Table i) × Ty =>
    Tree.node (tableHeader x.1) (rawCode x.2))
    (fun x => Curry (Regular.TreeEq x.1.2) x.2) := expose Compiler.joint_table

private abbrev Letters (p : Nat → Prop) (R : OneAtom.Relation) :=
  Both (fun a : {a : Ty // All p a} => rawCode a.val)
    (fun a => ∃ t, Rules.Scoped 0 t ∧ OneAtom.Local p R [] t a.val)

example (i : Nat) : Letters (fun j => j = i) Eq := expose (Compiler.one i)
example {i E} (h : Bounded i E) : Letters (fun j => j = i) (Eqv E) :=
  expose (Compiler.one_ground h)
example {i} (d : Regular.Table i) : Letters (fun j => j = i) (Regular.TreeEq d) :=
  expose (Compiler.one_table d)

example : Letters TwoNames.Two Eq ∧ Letters TwoNames.Two (fun _ _ => False) ∧
    Letters TwoNames.Two (Eqv TwoNames.equations) ∧ Letters TwoNames.Two TwoNames.tree :=
  ⟨expose Compiler.two.1,expose Compiler.two.2.1,expose Compiler.two.2.2.1,expose Compiler.two.2.2.2⟩

example (s : Rules.Sys) :
    Both (fun t : {A : Ty // Extensions.Legal s A} => rawCode t.val)
      (fun t => Extended s (Eqv TwoNames.equations) t.val) ∧
    Both (fun t : {A : Ty // Extensions.Legal s A} => rawCode t.val)
      (fun t => Extended s TwoNames.tree t.val) :=
  ⟨expose (Compiler.extensions s).1,expose (Compiler.extensions s).2⟩

end Contracts
