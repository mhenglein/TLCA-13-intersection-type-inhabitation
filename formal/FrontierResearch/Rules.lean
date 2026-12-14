/- Alessi, Barbanera, Dezani-Ciancaglini, Figs. 1-4 and Def. 14.
   A system index restricts both atoms and available rules. -/
namespace FrontierResearch.Rules

inductive Sys where
  | HL | HR | Sc | CDZ | DHM

open Sys

def Universal : Sys → Prop
  | Sc | CDZ | DHM => True
  | _ => False

inductive Ty (s : Sys) where
  | w
  | phi (ok : s ≠ Sc)
  | top (ok : Universal s)
  | arr (A B : Ty s)
  | meet (A B : Ty s)

open Ty
variable {s : Sys}

/-- Meet introduction in the preorder packages idempotence and monotonicity. -/
inductive Sub : Ty s → Ty s → Prop where
  | refl : Sub A A
  | trans : Sub A B → Sub B C → Sub A C
  | left : Sub (meet A B) A
  | right : Sub (meet A B) B
  | pair : Sub C A → Sub C B → Sub C (meet A B)
  | variance : Sub A' A → Sub B B' → Sub (arr A B) (arr A' B')
  | dist : Sub (meet (arr A B) (arr A C)) (arr A (meet B C))
  | greatest (u : Universal s) : Sub A (top u)
  | etaTop (u : Universal s) : Sub (top u) (arr (top u) (top u))
  | wPhi (p : s ≠ Sc) : Sub w (phi p)
  | phiIn (p : s ≠ Sc) : Sub (arr w (phi p)) (phi p)
  | phiOut (p : s ≠ Sc) : Sub (phi p) (arr w (phi p))
  | hlIn (p : s ≠ Sc) (h : s = HL ∨ s = CDZ) : Sub (arr (phi p) w) w
  | hlOut (p : s ≠ Sc) (h : s = HL ∨ s = CDZ) : Sub w (arr (phi p) w)
  | scIn (u : Universal s) (h : s = Sc ∨ s = DHM) : Sub (arr (top u) w) w
  | scOut (u : Universal s) (h : s = Sc ∨ s = DHM) : Sub w (arr (top u) w)
  | iIn (p : s ≠ Sc) (h : s = HR) : Sub (meet (arr (phi p) (phi p)) (arr w w)) w
  | iOut (p : s ≠ Sc) (h : s = HR) : Sub w (meet (arr (phi p) (phi p)) (arr w w))

/-- Pure terms with de Bruijn indices. Index zero is the nearest binder. -/
inductive Tm where
  | var (i : Nat)
  | app (m n : Tm)
  | lam (m : Tm)

def Scoped (k : Nat) : Tm → Prop
  | .var i => i < k
  | .app m n => Scoped k m ∧ Scoped k n
  | .lam m => Scoped (k+1) m

inductive Has : List (Ty s) → Tm → Ty s → Prop where
  | var : Γ[i]? = some A → Has Γ (.var i) A
  | lam : Has (A :: Γ) m B → Has Γ (.lam m) (arr A B)
  | app : Has Γ m (arr A B) → Has Γ n A → Has Γ (.app m n) B
  | both : Has Γ m A → Has Γ m B → Has Γ m (meet A B)
  | sub : Has Γ m A → Sub A B → Has Γ m B
  | any (u : Universal s) : Has Γ m (top u)

def Inhab (A : Ty s) : Prop := ∃ m, Scoped 0 m ∧ Has [] m A

def ident := Tm.lam (.var 0)

theorem identity (Γ : List (Ty s)) (A : Ty s) : Has Γ ident (arr A A) :=
  .lam (.var rfl)

/-- Identity also inhabits φ in every system where that atom exists. -/
theorem identity_phi (Γ : List (Ty s)) (p : s ≠ Sc) : Has Γ ident (phi p) :=
  .sub (.lam (.sub (.var rfl) (.wPhi p))) (.phiIn p)

theorem positive (s : Sys) : Inhab (s := s) (arr w w) :=
  ⟨ident, Nat.zero_lt_succ 0, identity [] w⟩

end FrontierResearch.Rules
