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

/-- Substitute W for ω and Ω, and P for φ. Bare typing has no universal
    rule or subsumption, so this preserves the subject,
    including the common term in both premises of a meet. -/
def replace {t : Sys} (W P : Ty s) : Ty t → Ty s
  | w | top _ => W
  | phi _ => P
  | arr A B => arr (replace W P A) (replace W P B)
  | meet A B => meet (replace W P A) (replace W P B)

theorem Bare.replace {t : Sys} (W P : Ty s) {Γ m} {A : Ty t} (d : Bare Γ m A) :
    Bare (Γ.map (Family.replace W P)) m (Family.replace W P A) := by
  induction d with
  | var h => exact .var (by rw [List.getElem?_map,h]; rfl)
  | lam _ f => exact .lam f
  | app _ _ f g => exact .app f g
  | both _ _ f g => exact .both f g
  | left _ f => exact .left f
  | right _ f => exact .right f

end FrontierResearch.Family
