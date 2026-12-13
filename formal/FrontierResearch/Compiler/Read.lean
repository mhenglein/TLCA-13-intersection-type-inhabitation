import FrontierResearch.Compiler.Words

namespace FrontierResearch.Compiler
open Computability
namespace Verification
def cons (x : Word) (s : Regs) : Regs
  | 0 => x
  | i+1 => s i

@[simp] theorem put_head (x s y) : put (cons x s) 0 y = cons y s := by
  funext i
  cases i <;> rfl

@[simp] theorem put_tail (x s i y) : put (cons x s) (i+1) y = cons x (put s i y) := by
  funext j
  cases j with
  | zero => rfl
  | succ j => simp [cons,put]

@[simp] theorem here (x s) : cons x s 0 = x := rfl
@[simp] theorem there (x s i) : cons x s (i+1) = s i := rfl

/-- Registers 0 and 1 hold the original input and proposed certificate.
    Registers 2–7 hold the remaining script, pending goals, errors, scratch,
    depth and the head under test. The rest hold a valuation. -/
def frame (x w s p e t d h : Word) (v : Regs) : Regs :=
  cons x (cons w (cons s (cons p (cons e (cons t (cons d (cons h v)))))))

abbrev box (x w s p e : Word) (v : Regs) : Regs := frame x w s p e [] [] [] v

def emptyVars : Regs := fun _ => []

def store (x w : Word) := box x w [] [] [] emptyVars

/-- A truncated tree is completed by leaves. Every choice therefore
    denotes a genuine tree. No successful genuine certificate needs padding. -/
inductive Reads : Word → Tree → Word → Prop where
  | pad : Reads [] .leaf []
  | leaf (w) : Reads (false::w) .leaf w
  | node : Reads w a u → Reads u b v → Reads (true::w) (.node a b) v

theorem Reads.shorter {w a u} (h : Reads w a u) : u.length ≤ w.length := by
  induction h <;> simp <;> omega

theorem Reads.exists (w) : ∃ a u, Reads w a u := by
  cases w with
  | nil => exact ⟨_,_,.pad⟩
  | cons c w =>
    cases c with
    | false => exact ⟨_,_,.leaf _⟩
    | true =>
      obtain ⟨a,u,e⟩ := Reads.exists w
      have lt := e.shorter
      obtain ⟨b,v,f⟩ := Reads.exists u
      exact ⟨_,_,.node e f⟩
termination_by w.length
decreasing_by all_goals simp only [List.length_cons]; omega

theorem Reads.exact (a w) : Reads (serialize a ++ w) a w := by
  induction a generalizing w with
  | leaf => exact .leaf _
  | node a b l r =>
    rw [serialize,List.cons_append,List.append_assoc]
    exact .node (l _) (r _)

def parseBody := Cmd.pop 2 (one 5 false) (one 5 false)
  (.push 6 false (.push 6 false (one 5 true)))

def parseLoop := Cmd.whilePop 6 .done parseBody .done

variable {x w s p e t d h u : Word} {v : Regs}

/-- One counter marker requests one complete tree. The proof carries
    the rest of the parsing loop as its continuation. -/
theorem parse_more {a out} (r : Reads s a u)
    (k : Run parseLoop (frame x w u p e ((serialize a).reverse ++ t) d h v) out) :
    Run parseLoop (frame x w s p e t (false :: d) h v) out := by
  induction r generalizing t d with
  | pad =>
    apply CExec.whileFalse (w := d) rfl _ k
    simp only [frame,put_tail,put_head]
    apply CExec.popEmpty rfl
    apply CExec.push
    simp only [put_tail,put_head,here,there]
    exact .done _
  | leaf w =>
    apply CExec.whileFalse (w := d) rfl _ k
    simp only [frame,put_tail,put_head]
    apply CExec.popFalse (w := w) rfl
    apply CExec.push
    simp only [put_tail,put_head,here,there]
    exact .done _
  | @node s a u b z _ _ l r =>
    simp only [serialize,List.reverse_cons,List.reverse_append,List.append_assoc,
      List.singleton_append] at k
    have m := l (t := true :: t) (d := false :: d) (r k)
    apply CExec.whileFalse (w := d) rfl _ m
    simp only [frame,put_tail,put_head]
    apply CExec.popTrue (w := s) rfl
    apply CExec.push
    apply CExec.push
    apply CExec.push
    simp only [put_tail,put_head,here,there]
    exact .done _

def parseOne (i : Nat) :=
  Cmd.seq (.push 6 false parseLoop) (transfer 5 (i+8))

theorem parse_one {a} (i : Nat) (r : Reads s a u) (z : v i = []) :
    Run (parseOne i) (box x w s p e v) (box x w u p e (put v i (serialize a))) := by
  let mid := frame x w u p e (serialize a).reverse [] [] v
  have first : Run (.push 6 false parseLoop) (box x w s p e v) mid := by
    apply CExec.push
    simp only [box,frame,put_tail,put_head,here,there]
    apply parse_more (d := []) (t := []) r
    rw [List.append_nil]
    exact .whileEmpty rfl (.done _)
  refine seq first ?_
  have f := transfer_run mid (show 5 ≠ i+8 by omega)
  simp only [mid,frame,put_head,put_tail,here,there,z,List.reverse_reverse,List.append_nil] at f
  exact f

end Verification

end FrontierResearch.Compiler
