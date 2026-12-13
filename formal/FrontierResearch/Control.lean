import FrontierResearch.Rules

namespace FrontierResearch.Control
open FrontierResearch.Rules Sys Ty
variable {s : Sys}

/-- A one-sided test. Truth need not supply one common term at a meet. -/
def Holds : Ty s → Prop
  | w => False
  | phi _ | top _ => True
  | arr A B => Holds A → Holds B
  | meet A B => Holds A ∧ Holds B

theorem monotone (other : s ≠ HR) {A B : Ty s} (h : Sub A B) :
    Holds A → Holds B := by
  induction h with
  | refl => exact id
  | trans _ _ f g => exact fun x => g (f x)
  | left => exact fun x => x.1
  | right => exact fun x => x.2
  | pair _ _ f g => exact fun x => ⟨f x, g x⟩
  | variance _ _ f g => exact fun k x => g (k (f x))
  | dist => exact fun k x => ⟨k.1 x, k.2 x⟩
  | greatest _ | wPhi _ | phiIn _ => exact fun _ => True.intro
  | etaTop _ | phiOut _ => exact fun _ _ => True.intro
  | hlIn _ _ | scIn _ _ => exact fun k => k True.intro
  | hlOut _ _ | scOut _ _ => exact fun x _ => x
  | iIn _ h | iOut _ h => exact False.elim (other h)

theorem sound (other : s ≠ HR) {Γ : List (Ty s)} {m : Tm} {A : Ty s}
    (d : Has Γ m A) : (∀ B ∈ Γ, Holds B) → Holds A := by
  induction d with
  | var h => exact fun env => env _ (List.mem_of_getElem? h)
  | lam _ ih =>
    intro env x
    apply ih
    intro B hb
    cases List.mem_cons.mp hb with
    | inl e => cases e; exact x
    | inr h => exact env B h
  | app _ _ f g => exact fun env => f env (g env)
  | both _ _ f g => exact fun env => ⟨f env, g env⟩
  | sub _ h ih => exact fun env => monotone other h (ih env)
  | any _ => exact fun _ => True.intro

theorem negative (s : Sys) (other : s ≠ HR) : ¬ Inhab (s := s) w := by
  rintro ⟨_, _, d⟩
  exact sound other d (by intro B h; cases h)

end FrontierResearch.Control
