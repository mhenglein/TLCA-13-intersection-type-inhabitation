import FrontierResearch.Family.Synchronized
import FrontierResearch.Compiler.Finite
import FrontierResearch.Computability.Finite

namespace FrontierResearch.Compiler
open Computability Family Family.Closure
variable {s : Rules.Sys}

/-- Identical type of inputs, serialization, tape semantics and predicate
    on both sides. Even a partial negative recognizer is impossible. -/
def OneSided {α : Type} (code : α → Tree) (P : α → Prop) :=
  Positive code P ∧ NoNegative code P

theorem full (z : Kit s) : OneSided (tyCode (s := s)) Rules.Inhab :=
  ⟨(all_positive s).1,full_neg z⟩

abbrev Narrow (s : Rules.Sys) := Restricted s

theorem Positive.restrict {α : Type} {code : α → Tree} {P : α → Prop}
    (h : Positive code P) (allowed : α → Prop) :
    Positive (fun a : Subtype allowed => code a.val) (fun a => P a.val) := by
  obtain ⟨m,v,e⟩ := h
  exact ⟨m,v,fun a => e a.val⟩

theorem narrow (z : Kit s) :
    OneSided (fun a : Narrow s => tyCode a.val) (fun a => Rules.Inhab a.val) ∧
    OneSided (fun a : Narrow s => tyCode a.val) (fun a => Plain a.val) :=
  ⟨⟨(all_positive s).1.restrict _,restricted_neg z⟩,
   ⟨(all_positive s).2.restrict _,bare_neg z⟩⟩

/-- One fixed machine on the HL rendering recognizes full inhabitation
    of the translated inputs in all three systems. -/
theorem common_machine :
    ∃ m : TapeMachine, ValidMachine m ∧ ∀ (a : NatDyad) {t} (z : Kit t),
      accepts m (serialize (tyCode (problem hl a.closed))) ↔ Rules.Inhab (problem z a.closed) := by
  refine ⟨compile .HL .bare,compile_ok ..,?_⟩
  intro a t z
  exact (compile_bare _).trans ((plain_iff hl _).symm.trans (reduction z _))

/-- Use the same bare machine on every mask formula. Only the
    fixed prefix differs between the φ and Ω padding systems. -/
theorem prefixed_machine (z : Kit s) (A : Form) :
    accepts (compile .HL .bare)
      (serialize (tyCode (Synchronized.prefixed (Synchronized.ordinary s) A))) ↔
    Rules.Inhab (target z A) :=
  (compile_bare _).trans (Synchronized.fixed_iff z A).symm

end FrontierResearch.Compiler
