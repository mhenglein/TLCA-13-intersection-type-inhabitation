import FrontierResearch.Boolean.Sentence

namespace FrontierResearch.Boolean
open Rules Ty Sys

namespace Controls

def pairType : S := meet (arr T (arr w w)) (arr w (arr T w))

def two : Tower where
  rows _ := ⟨Bool,false,[false,true],fun x => by cases x <;> simp⟩
  back _ r := r
  same _ _ := rfl
  comp _ _ _ := rfl

/-- This tower keeps every row. An Ω entry precludes a joint path choice. -/
theorem veto {C : two.Col 0} (r : two.Row 0) (e : C r = T) : two.Good C := by
  apply Tower.spec.mpr
  intro j h p hp _
  have bad : p r ∈ paths (C r) := hp r
  simp [e,T,paths] at bad

theorem opposite : ¬ (sentence pairType).Valid := by
  intro h
  have g := (characterization pairType).mp ((reduction _).mpr h) two
  let p (r : Bool) : Path := if r then [T,w] else [w,T]
  apply Tower.spec.mp g 0 (Nat.le_refl 0) p
  · intro r
    change p r ∈ paths pairType
    cases (show Bool from r) <;> simp [p,paths,pairType]
  · intro k
    cases k with
    | zero => exact veto true rfl
    | succ n =>
      cases n with
      | zero => exact veto false rfl
      | succ n => exact veto false (long_slot (by change 2 ≤ n+2; omega))

/-- No assumption that every function domain behaves like a free atom. -/
theorem nested : (sentence (arr (arr (arr w w) w) w)).Valid := by
  apply (reduction _).mp
  exact ⟨.lam (.app (.var 0) ident),⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩,
    .lam (.app (.var rfl) (identity _ _))⟩

theorem ground : ¬ (sentence w).Valid :=
  fun h => Tower.bottom_fails two 0 ((characterization _).mp ((reduction _).mpr h) two)

theorem unrestricted : (sentence T).Valid :=
  (reduction _).mp ⟨ident,Nat.zero_lt_succ _,.any (show Universal Sc from trivial)⟩

end Controls

end FrontierResearch.Boolean
