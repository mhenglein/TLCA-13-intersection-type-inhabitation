import FrontierResearch.Recognition.Typing
import FrontierResearch.Control

namespace FrontierResearch.Recognition
open Computability Tree Rules

/-- The integer 2246 encodes a lambda over ω followed by lookup of slot zero. -/
theorem identity_stage (s : Sys) :
    attempt .full (s := s) (.arr .w .w) 2246 = some Rules.ident ∧
    attempt .bare (s := s) (.arr .w .w) 2246 = some Rules.ident := by
  have h : sample 2246 = fork 1 leaf (fork 0 leaf leaf) := by
    simp [sample, word, parse, parseFuel, fork, numeral]
  simp only [attempt, h]
  constructor <;> rfl

theorem no_atom_stage (s : Sys) (other : s ≠ .HR) (n : Nat) :
    attempt .full (s := s) .w n = none := by
  cases h : attempt .full (s := s) .w n with
  | none => rfl
  | some m => exact (Control.negative s other ((positive _).mp ⟨n,m,h⟩)).elim

private def topProof (m : Tm) := fork 7 (termTree m) leaf
private def topCDZ : Ty .CDZ := .top trivial

/-- Open terms really have this typing. The final scope check rejects them. -/
theorem open_top :
    (check .full ([] : List (Ty .CDZ)) (topProof (.var 0))).isSome = true ∧
    witness .full topCDZ (topProof (.var 0)) = none := by
  constructor <;> rfl

theorem same_term_only :
    witness .full (.meet topCDZ topCDZ)
      (fork 3 (topProof Rules.ident) (topProof (.lam Rules.ident))) = none ∧
    witness .full (.meet topCDZ topCDZ)
      (fork 3 (topProof Rules.ident) (topProof Rules.ident)) = some Rules.ident := by
  constructor <;> rfl

/-- Subsumption needs the correct left endpoint. The bare checker cannot use it. -/
theorem subsumption_check :
    let idProof := fork 1 leaf (fork 0 leaf leaf)
    let rise := basis 4 (typeTree (s := .CDZ) (.arr .w .w))
    witness .full topCDZ (fork 6 idProof rise) = some Rules.ident ∧
    witness .full topCDZ (fork 6 idProof (basis 4)) = none ∧
    witness .bare topCDZ (fork 6 idProof rise) = none := by
  exact ⟨rfl, rfl, rfl⟩

end FrontierResearch.Recognition
