import FrontierResearch.TwoNames.Curry

namespace FrontierResearch.TwoNames
open Recursive.Syntax Family

theorem basic : OneAtom.InAlphabet Two (fun _ _ => False) (.arr a a) :=
  ⟨Rules.ident,Nat.zero_lt_succ _,.lam (Nat.zero_lt_succ 1) (.var rfl (Nat.zero_lt_succ 1))⟩

theorem bare_atom {R} (ok : Sound R) : ¬ Closed R a := by
  rintro ⟨t,h,k⟩
  exact Control.negative .HL hl.h ⟨t,h,fromCurry ok k⟩

theorem atomic_control : (¬ Closed (Eqv equations) a) ∧ (¬ Closed tree a) :=
  ⟨bare_atom (fun e => (ground e).1),bare_atom (fun e => (tree_sound e).1)⟩

/-- The middle judgment uses ordinary syntactic equality, with no quotient. -/
theorem raw (A : Dyad 0) : A.Valid ↔ Closed Eq (target A) :=
  unrestricted (by intro X Y e; cases e; exact .refl) A

def one (i : Nat) (A : Dyad 0) := OneAtom.encode i (target A)

theorem one_input (i : Nat) (A : Dyad 0) : All (fun j => j = i) (one i A) :=
  OneAtom.only _ _

theorem one_ordinary (i : Nat) (A : Dyad 0) :
    A.Valid ↔ OneAtom.InAlphabet (fun j => j = i) Eq (one i A) :=
  (raw A).trans (OneAtom.singleton i _)

theorem one_ground {i E} (h : Bounded i E) (A : Dyad 0) :
    A.Valid ↔ OneAtom.InAlphabet (fun j => j = i) (Eqv E) (one i A) :=
  (raw A).trans (OneAtom.ground_singleton h _)

theorem one_tree {i} (d : Regular.Table i) (A : Dyad 0) :
    A.Valid ↔ OneAtom.InAlphabet (fun j => j = i) (Regular.TreeEq d) (one i A) :=
  (raw A).trans (OneAtom.trees_singleton d _)

theorem any_ground {i E} (h : Bounded i E) (A : Dyad 0) :
    A.Valid ↔ Closed (Eqv E) (one i A) :=
  (raw A).trans (OneAtom.ground h _)

theorem any_tree {i} (d : Regular.Table i) (A : Dyad 0) :
    A.Valid ↔ Closed (Regular.TreeEq d) (one i A) :=
  (raw A).trans (OneAtom.trees d _)

end FrontierResearch.TwoNames
