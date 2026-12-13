import FrontierResearch.Compiler.Classification

namespace FrontierResearch.Compiler
open Computability
namespace Controls

/-- Independent bounded runner for a small check of the emitted rows.
    Only success has a logical implication. -/
def seen (m : TapeMachine) : Nat → Configuration → Bool
  | 0, c => decide (c.state = m.accept)
  | n+1, c =>
    if c.state = m.accept then true
    else if c.state = m.reject then false
    else match step m c with
      | none => false
      | some d => seen m n d

theorem seen_sound {m n c} (h : seen m n c = true) : Runs m c .accept := by
  induction n generalizing c with
  | zero => exact .accept (of_decide_eq_true h)
  | succ n ih =>
    rw [seen] at h
    split at h
    next a => exact .accept a
    next a =>
      split at h
      next => contradiction
      next b =>
        cases g : lookup m c.state c.tape.head with
        | none => simp [step,g] at h
        | some t =>
          simp [step,g] at h
          exact .step a b g rfl (ih h)

/-- Push another register above the input, skip it, remove the input,
    miss at the end, then read back the first push through a hole. -/
def fixture : Code :=
  [.push 1 true 1,.pop 0 0 2 0,.pop 0 3 0 0,.pop 1 0 0 4,.halt]

theorem real_table : accepts (machine fixture) [false] :=
  seen_sound (n := 22) (by decide)

theorem stuck : ¬ accepts (machine []) [] := by
  rw [machine_iff]
  intro h
  obtain ⟨n,k⟩ := Verification.counted h
  suffices ∀ j s, ¬ Verification.Ends [] j 0 s from this n _ k
  intro j
  induction j with
  | zero => intro s d; cases d with | done e => cases e
  | succ j ih =>
    intro s d
    cases d with
    | step e t => cases e; exact ih _ t

theorem identity (s : Rules.Sys) :
    accepts (compile s .full) (serialize (tyCode (.arr .w .w : Rules.Ty s))) ∧
    accepts (compile s .bare) (serialize (tyCode (.arr .w .w : Rules.Ty s))) := by
  rw [compile_full,compile_bare]
  exact ⟨Rules.positive s,Rules.ident,Nat.zero_lt_succ _,.lam (.var rfl)⟩

theorem negative (s : Rules.Sys) (h : s ≠ .HR) :
    ¬ accepts (compile s .full) (serialize (tyCode (.w : Rules.Ty s))) :=
  fun a => Control.negative s h ((compile_full _).mp a)

theorem open_top :
    ¬ candidate (indexed .CDZ .full) .leaf (tyCode (.top trivial : Rules.Ty .CDZ)) (.var 0) :=
  fun h => Nat.lt_irrefl 0 (candidate_sound (indexed_sound _ _) h).1

open Recursive.Reduction in
theorem recursive_pair :
    accepts groundMachine (serialize (.node (equationsHeader loopE) (atom 1))) ∧
    ¬ accepts groundMachine (serialize (.node (equationsHeader loopE) (atom 2))) :=
  ⟨(ground_search loopE (.atom 1)).mpr ((Recognition.Curry.ground_iff _ _).mpr loop_yes),
    fun h => loop_no ((Recognition.Curry.ground_iff _ _).mp ((ground_search loopE (.atom 2)).mp h))⟩

end Controls

end FrontierResearch.Compiler
