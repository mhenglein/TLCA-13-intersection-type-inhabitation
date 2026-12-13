import FrontierResearch.Compiler.Engine

namespace FrontierResearch.Compiler
open Computability
namespace Verification
abbrev Run (c : Cmd) (s t : Regs) := CExec c s .returned t

variable {s t u : Regs} {i j k : Nat} {x y : Word}

theorem seq {c d} (a : Run c s t) (b : Run d t u) : Run (.seq c d) s u :=
  .seqReturned a b

theorem at_self : put s i x i = x := if_pos rfl
theorem at_other (ne : j ≠ i) : put s i x j = s j := if_neg ne

theorem reset : put s i (s i) = s := by
  funext j
  by_cases e : j = i <;> simp [put,e]

theorem twice : put (put s i x) i y = put s i y := by
  funext j
  by_cases e : j = i <;> simp [put,e]

theorem commute (ne : i ≠ j) : put (put s i x) j y = put (put s j y) i x := by
  funext l
  by_cases e : l = j <;> simp [put,e,Ne.symm ne]

def one (i) (b) := Cmd.push i b .done
def clear (i) := Cmd.whilePop i .done .done .done
def transfer (i j) := Cmd.whilePop i .done (one j false) (one j true)
def duplicate (i j k) :=
  let body b := Cmd.push j b (one k b)
  Cmd.whilePop i .done (body false) (body true)

/-- Destructively reverse a register into a second register. -/
theorem transfer_run (s : Regs) (ne : i ≠ j) :
    Run (transfer i j) s (put (put s i []) j ((s i).reverse ++ s j)) := by
  generalize h : s i = w
  induction w generalizing s with
  | nil =>
    rw [← h, reset, h, List.reverse_nil, List.nil_append, reset]
    exact .whileEmpty h (.done _)
  | cons b w ih =>
    have a := ih (put (put s i w) j (b :: s j)) (by rw [at_other ne,at_self])
    have e : put (put (put s i w) j (b :: s j)) i [] = put (put s i []) j (b :: s j) := by
      rw [← commute ne,twice]
    rw [at_self,e,twice] at a
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    cases b
    · exact .whileFalse h (.push (by rw [at_other (Ne.symm ne)]; exact .done _)) a
    · exact .whileTrue h (.push (by rw [at_other (Ne.symm ne)]; exact .done _)) a

theorem clear_run (i) (s : Regs) : Run (clear i) s (put s i []) := by
  generalize h : s i = w
  induction w generalizing s with
  | nil =>
    rw [← h,reset]
    exact .whileEmpty h (.done _)
  | cons b w ih =>
    have e := ih (put s i w) at_self
    rw [twice] at e
    cases b
    · exact .whileFalse h (.done _) e
    · exact .whileTrue h (.done _) e

theorem duplicate_run (s : Regs) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Run (duplicate i j k) s
      (put (put (put s i []) j ((s i).reverse ++ s j)) k ((s i).reverse ++ s k)) := by
  generalize h : s i = w
  induction w generalizing s with
  | nil =>
    rw [← h, reset, h, List.reverse_nil, List.nil_append, List.nil_append, reset, reset]
    exact .whileEmpty h (.done _)
  | cons b w ih =>
    let u := put (put (put s i w) j (b :: s j)) k (b :: s k)
    have a := ih u (by unfold u; rw [at_other ik,at_other ij,at_self])
    have e (x y) : put (put (put u i []) j x) k y = put (put (put s i []) j x) k y := by
      funext l
      by_cases g : l = k
      · simp [put,g]
      by_cases f : l = j
      · simp [put,f,jk]
      by_cases t : l = i <;> simp [u,put,g,f,t,ij,ik]
    rw [e, show u j = b :: s j by unfold u; rw [at_other jk,at_self], show u k = b :: s k from at_self] at a
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    have step : Run (.push j b (one k b)) (put s i w) u := by
      apply CExec.push
      apply CExec.push
      rw [at_other (Ne.symm jk),at_other (Ne.symm ik),at_other (Ne.symm ij)]
      exact .done _
    cases b
    · exact .whileFalse h step a
    · exact .whileTrue h step a

def copy (i j k) := Cmd.seq (transfer i k) (duplicate k i j)

theorem copy_run (s : Regs) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (z : s k = []) :
    Run (copy i j k) s (put s j (s i ++ s j)) := by
  refine seq (transfer_run s ik) ?_
  have a := duplicate_run (put (put s i []) k ((s i).reverse ++ s k))
    (Ne.symm ik) (Ne.symm jk) ij
  have e : put (put (put s i []) k []) i (s i) = s := by
    rw [commute ik,twice,show put s k [] = s by rw [← z,reset],reset]
  rw [at_self,at_other ik,at_self,at_other jk,at_other (Ne.symm ij),twice,z,
    List.append_nil,List.reverse_reverse,List.append_nil,e] at a
  rw [z,List.append_nil]
  exact a

end Verification

end FrontierResearch.Compiler
