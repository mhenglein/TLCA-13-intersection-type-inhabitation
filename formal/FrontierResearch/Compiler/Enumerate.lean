import FrontierResearch.Compiler.Trial

namespace FrontierResearch.Compiler
open Computability
namespace Verification

/-- Shorter words precede longer ones. The first bit changes fastest. -/
def next : Word → Word
  | [] => [false]
  | false :: w => true :: w
  | true :: w => false :: next w

def nth : Nat → Word
  | 0 => []
  | n+1 => next (nth n)

theorem even_odd (n) :
    nth (2*n+1) = false :: nth n ∧ nth (2*n+2) = true :: nth n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n h =>
    have a : nth (2*(n+1)+1) = false :: nth (n+1) := by
      rw [show 2*(n+1) = 2*n+2 by omega,nth,h.2]
      rfl
    exact ⟨a,by rw [nth,a]; rfl⟩

theorem exhaustive (w : Word) : ∃ n, nth n = w := by
  induction w with
  | nil => exact ⟨0,rfl⟩
  | cons b w ih =>
    obtain ⟨n,rfl⟩ := ih
    cases b
    · exact ⟨_,(even_odd n).1⟩
    · exact ⟨_,(even_odd n).2⟩

def carry := Cmd.pop 1 (one 1 false) (one 1 true) (.push 3 false (one 2 false))
def increment := Cmd.push 2 false (.whilePop 2 (transfer 3 1) carry .done)

theorem carry_run (x w r) :
    Run (.whilePop 2 (transfer 3 1) carry .done) (mark x w [false] r [])
      (store x (r.reverse ++ next w)) := by
  have endRun (r u : Word) : Run (transfer 3 1) (mark x u [] r []) (store x (r.reverse ++ u)) := by
    have e := transfer_run (mark x u [] r []) (show 3 ≠ 1 by decide)
    simp only [mark,box,frame,here,there,put_head,put_tail] at e
    exact e
  induction w generalizing r with
  | nil =>
    apply CExec.whileFalse (w := []) rfl _ (.whileEmpty rfl (endRun r [false]))
    simp only [mark,box,frame,put_head,put_tail]
    apply CExec.popEmpty rfl
    apply CExec.push
    simp only [put_head,put_tail,here,there]
    exact .done _
  | cons b w ih =>
    cases b with
    | false =>
      apply CExec.whileFalse (w := []) rfl _ (.whileEmpty rfl (endRun r (true :: w)))
      simp only [mark,box,frame,put_head,put_tail]
      apply CExec.popFalse (w := w) rfl
      apply CExec.push
      simp only [put_head,put_tail,here,there]
      exact .done _
    | true =>
      have k := ih (false :: r)
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at k
      apply CExec.whileFalse (w := []) rfl _ k
      simp only [mark,box,frame,put_head,put_tail]
      apply CExec.popTrue (w := w) rfl
      apply CExec.push
      apply CExec.push
      simp only [put_head,put_tail,here,there]
      exact .done _

theorem increment_run (x w) : Run increment (store x w) (store x (next w)) := by
  apply CExec.push
  simp only [store,box,frame,here,there,put_head,put_tail]
  exact carry_run x w []

def advance := Cmd.pop 4 .halt .halt increment

theorem failed (x w) : Run advance (verdict x w false) (store x (next w)) := by
  apply CExec.popTrue (w := []) rfl
  simp only [verdict,mark,box,frame,put_head,put_tail,Bool.false_eq_true,↓reduceIte]
  exact increment_run x w

end Verification

end FrontierResearch.Compiler
