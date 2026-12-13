import FrontierResearch.Compiler.Read

namespace FrontierResearch.Compiler
open Computability
namespace Verification
variable {x w s p e u : Word}

def values (n : Nat) (f : Nat → Tree) : Regs :=
  fun i => if i < n then serialize (f i) else []

theorem values_succ (n f) :
    values (n+1) f = put (values n f) n (serialize (f n)) := by
  funext i
  by_cases h : i = n
  · simp [h,values,put]
  · simp [values,put,h,show i < n+1 ↔ i < n by omega]

theorem values_zero (f) : values 0 f = emptyVars := by
  funext i
  simp [values,emptyVars]

def assign : Nat → Cmd
  | 0 => .done
  | n+1 => .seq (assign n) (parseOne n)

def releaseVars : Nat → Cmd
  | 0 => .done
  | n+1 => .seq (clear (n+8)) (releaseVars n)

theorem release_run (n f) :
    Run (releaseVars n) (box x w s p e (values n f)) (box x w s p e emptyVars) := by
  induction n with
  | zero => rw [values_zero]; exact .done _
  | succ n ih =>
    have h : put (values (n+1) f) n [] = values n f := by
      rw [values_succ,twice]
      exact (show put (values n f) n [] = values n f from
        (show [] = values n f n by simp [values]) ▸ reset)
    have c := clear_run (n+8) (box x w s p e (values (n+1) f))
    simp only [box,frame,put_tail,h] at c
    exact seq c ih

theorem assign_run (n) (x w s p e : Word) :
    ∃ f, ∃ u : Word, u.length ≤ s.length ∧
      Run (assign n) (box x w s p e emptyVars) (box x w u p e (values n f)) := by
  induction n with
  | zero =>
    refine ⟨fun _ => .leaf,s,Nat.le_refl _,?_⟩
    rw [values_zero]
    exact .done _
  | succ n ih =>
    obtain ⟨f,t,l,g⟩ := ih
    obtain ⟨a,u,r⟩ := Reads.exists t
    let f' := fun i => if i = n then a else f i
    have same : values n f' = values n f := by
      funext i
      by_cases h : i = n <;> simp [values,f',h]
    refine ⟨f',u,Nat.le_trans r.shorter l,seq g ?_⟩
    rw [values_succ,same,show f' n = a by simp [f']]
    exact parse_one n r (by simp [values])

def assignment (f : Nat → Tree) : Nat → Word
  | 0 => []
  | n+1 => assignment f n ++ serialize (f n)

theorem assign_exact (n f) :
    Run (assign n) (box x w (assignment f n ++ u) p e emptyVars) (box x w u p e (values n f)) := by
  induction n generalizing u with
  | zero => rw [values_zero]; exact .done _
  | succ n ih =>
    rw [assignment,List.append_assoc,values_succ]
    exact seq ih (parse_one n (Reads.exact _ _) (by simp [values]))

end Verification

end FrontierResearch.Compiler
