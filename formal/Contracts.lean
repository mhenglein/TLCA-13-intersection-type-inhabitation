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

end Contracts
