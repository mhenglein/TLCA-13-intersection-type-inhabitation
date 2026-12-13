import FrontierResearch.Rules

namespace FrontierResearch.Family
open Rules Ty
variable {s : Sys}

/-- No order or universal rule. Both meet projections preserve the subject. -/
inductive Bare : List (Ty s) → Tm → Ty s → Prop where
  | var : Γ[i]? = some A → Bare Γ (.var i) A
  | lam : Bare (A :: Γ) m B → Bare Γ (.lam m) (arr A B)
  | app : Bare Γ m (arr A B) → Bare Γ t A → Bare Γ (.app m t) B
  | both : Bare Γ m A → Bare Γ m B → Bare Γ m (meet A B)
  | left : Bare Γ m (meet A B) → Bare Γ m A
  | right : Bare Γ m (meet A B) → Bare Γ m B

def Plain (A : Ty s) := ∃ m, Scoped 0 m ∧ Bare [] m A

theorem Bare.has {A : Ty s} {Γ m} (h : Bare Γ m A) : Has Γ m A := by
  induction h with
  | var i => exact .var i
  | lam _ f => exact .lam f
  | app _ _ f g => exact .app f g
  | both _ _ f g => exact .both f g
  | left _ f => exact .sub f .left
  | right _ f => exact .sub f .right

theorem Plain.inhab {A : Ty s} (h : Plain A) : Inhab A := by
  obtain ⟨m,c,d⟩ := h
  exact ⟨m,c,d.has⟩

end FrontierResearch.Family
