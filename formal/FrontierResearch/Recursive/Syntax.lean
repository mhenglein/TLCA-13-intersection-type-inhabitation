import FrontierResearch.Rules

namespace FrontierResearch.Recursive.Syntax
open Rules (Tm Scoped)

inductive Ty where
  | atom (i : Nat)
  | arr (A B : Ty)
  | meet (A B : Ty)

open Ty

abbrev Equations := List (Ty × Ty)

/-- Ground conversion, with no substitution of types for atoms. -/
inductive Eqv (E : Equations) : Ty → Ty → Prop where
  | given : (A,B) ∈ E → Eqv E A B
  | refl : Eqv E A A
  | symm : Eqv E A B → Eqv E B A
  | trans : Eqv E A B → Eqv E B C → Eqv E A C
  | arr : Eqv E A C → Eqv E B D → Eqv E (arr A B) (arr C D)
  | meet : Eqv E A C → Eqv E B D → Eqv E (meet A B) (meet C D)

abbrev Ctx := List Ty

/-- D with an explicit conversion relation. Use equality for ordinary D. -/
inductive Der (R : Ty → Ty → Prop) : Ctx → Tm → Ty → Prop where
  | var : Γ[i]? = some A → Der R Γ (.var i) A
  | lam : Der R (A :: Γ) m B → Der R Γ (.lam m) (arr A B)
  | app : Der R Γ m (arr A B) → Der R Γ n A → Der R Γ (.app m n) B
  | both : Der R Γ m A → Der R Γ m B → Der R Γ m (meet A B)
  | left : Der R Γ m (meet A B) → Der R Γ m A
  | right : Der R Γ m (meet A B) → Der R Γ m B
  | conv : Der R Γ m A → R A B → Der R Γ m B

def Closed (R : Ty → Ty → Prop) (A : Ty) := ∃ t, Scoped 0 t ∧ Der R [] t A

theorem wellScoped {R Γ m A} (d : Der R Γ m A) : Scoped Γ.length m := by
  induction d with
  | var h => exact (List.getElem?_eq_some_iff.mp h).elim (fun hi _ => hi)
  | lam _ h => exact h
  | app _ _ f x => exact ⟨f,x⟩
  | both _ _ h _ | left _ h | right _ h | conv _ _ h => exact h

def All (p : Nat → Prop) : Ty → Prop
  | atom i => p i
  | arr A B | meet A B => All p A ∧ All p B

abbrev Clean (b : Nat) := All (fun i => b ≤ i)
abbrev Old (b : Nat) := All (fun i => i < b)

def Bounded (b : Nat) (E : Equations) :=
  ∀ A B, (A,B) ∈ E → Old b A ∧ Old b B

end FrontierResearch.Recursive.Syntax
