import FrontierResearch.Rules

namespace FrontierResearch.HR
open FrontierResearch.Rules Sys Ty

def depth : Ty HR → Nat
  | w | phi _ => 0
  | top u => False.elim u
  | arr _ B => depth B + 1
  | meet A B => max (depth A) (depth B)

def tower : Nat → Tm
  | 0 => ident
  | n+1 => .lam (tower n)

theorem tower_scoped (n k : Nat) : Scoped k (tower n) := by
  induction n generalizing k with
  | zero => exact Nat.zero_lt_succ k
  | succ n ih => exact ih (k+1)

private theorem atoms (n : Nat) (Γ : List (Ty HR)) : Has Γ (tower n) w := by
  have p : HR ≠ Sc := by intro e; cases e
  induction n generalizing Γ with
  | zero =>
    exact .sub (.both (identity Γ (phi p)) (identity Γ w)) (.iIn p rfl)
  | succ n ih =>
    exact .sub (.both (.lam (.sub (ih (phi p :: Γ)) (.wPhi p)))
                      (.lam (ih (w :: Γ)))) (.iIn p rfl)

/-- Every larger depth works too. This synchronizes the two meet premises. -/
theorem tower_has (A : Ty HR) (n : Nat) (Γ : List (Ty HR))
    (h : depth A ≤ n) : Has Γ (tower n) A := by
  induction A generalizing n Γ with
  | w => exact atoms n Γ
  | phi p => exact .sub (atoms n Γ) (.wPhi p)
  | top u => exact False.elim u
  | arr A B _ ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n => exact .lam (ih n (A :: Γ) (Nat.le_of_succ_le_succ h))
  | meet A B ha hb =>
    exact .both (ha n Γ (Nat.le_trans (Nat.le_max_left _ _) h))
                (hb n Γ (Nat.le_trans (Nat.le_max_right _ _) h))

theorem hr_all (A : Ty HR) : Inhab A :=
  ⟨tower (depth A), tower_scoped _ _, tower_has A _ [] (Nat.le_refl _)⟩

end FrontierResearch.HR
