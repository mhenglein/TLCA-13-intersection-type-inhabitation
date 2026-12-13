import FrontierResearch.Recognition.Typing

namespace FrontierResearch.Recognition
open Rules Family
variable {α : Type}

/-- Unbounded search. Here the bottom value of the partial fixed point
    denotes divergence. The loop never returns a negative answer. -/
def firstHit (f : Nat → Option α) (i : Nat) : Option α :=
  match f i with
  | some x => some x
  | none => firstHit f (i+1)
partial_fixpoint

open Lean.Order in
theorem firstHit_sound (f : Nat → Option α) :
    ∀ i x, firstHit f i = some x → ∃ n, f n = some x := by
  refine firstHit.fixpoint_induct f (fun g => ∀ i x, g i = some x → ∃ n, f n = some x) ?_ ?_
  · exact admissible_pi_apply _ fun _ => admissible_pi _ fun x => Option.admissible_eq_some _ x
  · intro g ih i x h
    dsimp only at h
    split at h
    · cases h
      exact ⟨i, ‹_›⟩
    · exact ih _ _ h

theorem firstHit_complete (f : Nat → Option α) (i n : Nat) {x} (h : f (i+n) = some x) :
    ∃ y, firstHit f i = some y := by
  induction n generalizing i with
  | zero => exact ⟨x, by rw [firstHit, show f i = some x from h]⟩
  | succ n ih =>
    rw [firstHit]
    split
    · exact ⟨_, rfl⟩
    · apply ih
      rwa [show i+1+n = i+(n+1) by omega]

theorem firstHit_iff (f : Nat → Option α) :
    (∃ x, firstHit f 0 = some x) ↔ ∃ n x, f n = some x := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨n,e⟩ := firstHit_sound f 0 x h
    exact ⟨n,x,e⟩
  · rintro ⟨n,x,h⟩
    exact firstHit_complete f 0 n (x := x) (by simpa)

variable {s : Sys}

def search (k : Mode) (A : Ty s) := firstHit (attempt k A) 0

theorem search_sound (k : Mode) (A : Ty s) (m : Tm) (h : search k A = some m) :
    Scoped 0 m ∧ Typing k [] m A :=
  (attempts_iff k A m).mp (firstHit_sound _ _ m h)

theorem search_iff (A : Ty s) : (∃ m, search .full A = some m) ↔ Inhab A :=
  (firstHit_iff _).trans (positive A)

theorem bare_search_iff (A : Ty s) : (∃ m, search .bare A = some m) ↔ Plain A :=
  (firstHit_iff _).trans (plain_positive A)

end FrontierResearch.Recognition
