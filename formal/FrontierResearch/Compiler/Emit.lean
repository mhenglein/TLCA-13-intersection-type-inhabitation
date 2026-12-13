import FrontierResearch.Compiler.Valuation

namespace FrontierResearch.Compiler
open Computability
namespace Verification

def arity : Pat → Nat
  | .leaf => 0
  | .node a b => max (arity a) (arity b)
  | .var i => i+1

def limit : List Pat → Nat
  | [] => 0
  | a :: as => max (arity a) (limit as)

def emit (i : Nat) : Pat → Cmd
  | .leaf => one i false
  | .node a b => .seq (emit i b) (.seq (emit i a) (one i true))
  | .var j => copy (j+8) i 5

def emitList (i : Nat) : List Pat → Cmd
  | [] => .done
  | a :: as => .seq (emitList i as) (emit i a)

def encoded (f : Nat → Tree) (ts : List Pat) := ts.flatMap (fun a => serialize (a.eval f))

variable {i n : Nat} {s : Regs} {f : Nat → Tree}

/-- Below register 8, only the destination changes. -/
structure Ready (i n : Nat) (s : Regs) (f : Nat → Tree) : Prop where
  small : i < 8
  distinct : i ≠ 5
  spare : s 5 = []
  val : ∀ j, j < n → s (j+8) = serialize (f j)

theorem Ready.update (h : Ready i n s f) (w) : Ready i n (put s i w) f :=
  ⟨h.small,h.distinct,by rw [at_other (Ne.symm h.distinct),h.spare],
    fun j l => by rw [at_other (show j+8 ≠ i by have := h.small; omega),h.val j l]⟩

theorem emit_run (h : Ready i n s f) (a) (l : arity a ≤ n) :
    Run (emit i a) s (put s i (serialize (a.eval f) ++ s i)) := by
  induction a generalizing s with
  | leaf => exact .push (.done _)
  | var j =>
    have e := copy_run s (show j+8 ≠ i by have := h.small; omega)
      (show j+8 ≠ 5 by omega) h.distinct h.spare
    rw [h.val j l] at e
    exact e
  | node a b left right =>
    obtain ⟨x,y⟩ := Nat.max_le.mp l
    refine seq (right h y) (seq (left (h.update _) x) ?_)
    apply CExec.push
    simp only [Pat.eval,serialize,List.cons_append,List.append_assoc,at_self,twice]
    exact .done _

theorem emit_list (h : Ready i n s f) (as) (l : limit as ≤ n) :
    Run (emitList i as) s (put s i (encoded f as ++ s i)) := by
  induction as generalizing s with
  | nil =>
    change Run .done s (put s i (s i))
    rw [reset]
    exact .done _
  | cons a as ih =>
    obtain ⟨x,y⟩ := Nat.max_le.mp l
    refine seq (ih h y) ?_
    have r := emit_run (h.update (encoded f as ++ s i)) a x
    rw [at_self,twice] at r
    simpa only [encoded,List.flatMap_cons,List.append_assoc] using r

theorem ready {x w u p e z} (l : i < 8) (d : i ≠ 5) :
    Ready i n (frame x w u p e [] [] z (values n f)) f := by
  refine ⟨l,d,rfl,?_⟩
  intro j h
  change values n f j = _
  simp [values,h]

end Verification

end FrontierResearch.Compiler
