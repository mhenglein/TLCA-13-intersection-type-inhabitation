import FrontierResearch.Compiler.Linearize

namespace FrontierResearch.Compiler
open Computability
namespace Verification

def startTrial := Cmd.seq (copy 1 2 5) (copy 0 3 5)

theorem start_run (x w) : Run startTrial (store x w) (mark x w w x []) := by
  have a := copy_run (store x w) (show 1 ≠ 2 by decide) (show 1 ≠ 5 by decide) (by decide) rfl
  have b := copy_run (mark x w w [] []) (show 0 ≠ 3 by decide) (show 0 ≠ 5 by decide) (by decide) rfl
  simp only [store,mark,box,frame,here,there,put_head,put_tail,List.append_nil] at a b
  exact seq a b

def failTrial := Cmd.seq (clear 3) (.seq (clear 4) bad)
def finishTrial := Cmd.pop 3 (.pop 4 .done failTrial failTrial) failTrial failTrial

def verdict (x w : Word) (ok : Bool) := mark x w [] [] (if ok then [] else [true])

theorem failure (x w q e) : Run failTrial (mark x w [] q e) (verdict x w false) := by
  have a := clear_run 3 (mark x w [] q e)
  have b := clear_run 4 (mark x w [] [] e)
  simp only [mark,box,frame,put_head,put_tail] at a b
  exact seq a (seq b (bad_run ..))

theorem finish_ok (x w) : Run finishTrial (store x w) (store x w) :=
  .popEmpty rfl (.popEmpty rfl (.done _))

theorem finish_run (x w q e) : ∃ ok, Run finishTrial (mark x w [] q e) (verdict x w ok) ∧
    (ok = true → e = [] ∧ q = []) := by
  cases q with
  | nil =>
    cases e with
    | nil => exact ⟨true,finish_ok x w,by simp⟩
    | cons b e =>
      refine ⟨false,.popEmpty rfl ?_,by simp⟩
      cases b
      · apply CExec.popFalse (w := e) rfl
        simp only [mark,box,frame,put_head,put_tail]
        exact failure x w [] e
      · apply CExec.popTrue (w := e) rfl
        simp only [mark,box,frame,put_head,put_tail]
        exact failure x w [] e
  | cons b q =>
    refine ⟨false,?_,by simp⟩
    cases b
    · apply CExec.popFalse (w := q) rfl
      simp only [mark,box,frame,put_head,put_tail]
      exact failure x w q e
    · apply CExec.popTrue (w := q) rfl
      simp only [mark,box,frame,put_head,put_tail]
      exact failure x w q e

def trial (L : Theory) := Cmd.seq startTrial (.seq (verify L) finishTrial)

theorem trial_total (L a w) : ∃ ok,
    Run (trial L) (store (serialize a) w) (verdict (serialize a) w ok) ∧
    (ok = true → Prov L a) := by
  obtain ⟨p,e,d,clean⟩ := verify_total L (serialize a) w w (serialize a) []
  obtain ⟨ok,t,h⟩ := finish_run (serialize a) w p e
  refine ⟨ok,seq (start_run _ _) (seq d t),?_⟩
  intro yes
  have u := (clean (h yes).1 (h yes).2).2
  exact (Solvable.split (p := []) (by rwa [List.append_nil])).1

theorem trial_complete {L a} (d : Prov L a) :
    ∃ w, Run (trial L) (store (serialize a) w) (verdict (serialize a) w true) := by
  obtain ⟨w,r⟩ := verify_exact d (serialize a)
  exact ⟨w,seq (start_run _ _) (seq r (finish_ok _ _))⟩

end Verification

end FrontierResearch.Compiler
