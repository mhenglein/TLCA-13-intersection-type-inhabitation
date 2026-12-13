import FrontierResearch.Computability.Tape

namespace FrontierResearch.Recognition
open Computability

/-- Successive positive numbers choose a bit and a strictly smaller suffix.
    Zero is the empty word. No list of all earlier guesses is built. -/
def word : Nat → List Bool
  | 0 => []
  | n+1 => decide (n % 2 = 1) :: word (n / 2)

theorem word_surj (l : List Bool) : ∃ n, word n = l := by
  induction l with
  | nil => exact ⟨0, by rw [word]⟩
  | cons b l ih =>
    obtain ⟨n, rfl⟩ := ih
    cases b
    · refine ⟨2*n + 1, ?_⟩
      rw [word, show 2*n / 2 = n by omega, show 2*n % 2 = 0 by omega]
      rfl
    · refine ⟨2*n + 1 + 1, ?_⟩
      rw [word, show (2*n+1) / 2 = n by omega, show (2*n+1) % 2 = 1 by omega]
      rfl

/-- Invalid guesses can repeat a tree. Every complete serialization occurs. -/
def sample (n : Nat) : Tree := ((parse (word n)).getD (.leaf, [])).1

theorem sample_surj (t : Tree) : ∃ n, sample n = t := by
  obtain ⟨n, h⟩ := word_surj (serialize t)
  exact ⟨n, by simp [sample, h, parse_serialize]⟩

end FrontierResearch.Recognition
