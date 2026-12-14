import FrontierResearch.Computability.Lower

/-! Simulation verifies the loader and transition program. Finite applies
    them to the base systems. Here the theory can itself be an input. -/

namespace FrontierResearch.Computability
open Tree Family.Closure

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
