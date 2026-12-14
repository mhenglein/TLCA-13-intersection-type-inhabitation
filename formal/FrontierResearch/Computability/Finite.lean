import FrontierResearch.Family.Reduction
import FrontierResearch.Computability.Query
import FrontierResearch.Computability.FiniteTypes
import FrontierResearch.Computability.Simulation

namespace FrontierResearch.Computability
open Tree Family Family.Closure

/-- Restrict the decision problem itself. Nothing is required of a
    checker on inputs outside the indicated syntax. -/
abbrev HardOn {α : Type} (code : α → Tree) (allowed P : α → Prop) :=
  Hard (fun x : Subtype allowed => code x.val) (fun x => P x.val)

theorem closed_hard : Hard (fun a : Dyad 0 => scopedCode a) Dyad.Valid :=
  (dyadic_negative.transfer NatDyad.closed closing closed_run NatDyad.valid_iff_closed).hard

/-- Only the image of the compiler needs a comparison. In particular
    the bare and full predicates can differ elsewhere in this domain. -/
abbrev Restricted (s : Rules.Sys) := {A : Rules.Ty s // ∃ c, A = .arr c .w ∧ Shape c}

theorem family_program {s : Rules.Sys} (z : Kit s) (P : Rules.Ty s → Prop)
    (lower : ∀ A, Plain (problem z A) → P (problem z A))
    (upper : ∀ A, P (problem z A) → Rules.Inhab (problem z A)) :
    NoNegativeProgram (fun a : Restricted s => tyCode a.val) (fun a => P a.val) :=
  dyadic_negative.transfer (fun a => ⟨problem z a.closed,restricted z a.closed⟩)
    (typeProg (atom 0) (atom 1)) (family_run z) fun a =>
      a.valid_iff_closed.trans
        ⟨fun v => lower _ (valid_plain z _ v),fun t => (reduction z _).mpr (upper _ t)⟩

theorem restricted_program {s : Rules.Sys} (z : Kit s) :
    NoNegativeProgram (fun a : Restricted s => tyCode a.val) (fun a => Rules.Inhab a.val) :=
  family_program z Rules.Inhab (fun _ => Plain.inhab) (fun _ => id)

theorem full_program {s : Rules.Sys} (z : Kit s) :
    NoNegativeProgram (tyCode (s := s)) Rules.Inhab :=
  fun p h => restricted_program z p (fun t => h t.val)

theorem family_hard {s : Rules.Sys} (z : Kit s) :
    Hard (tyCode (s := s)) Rules.Inhab :=
  (full_program z).hard

theorem restricted_hard {s : Rules.Sys} (z : Kit s) :
    HardOn (tyCode (s := s)) (fun t => ∃ c, t = .arr c .w ∧ Shape c) Rules.Inhab :=
  (restricted_program z).hard

theorem hl_hard : Hard (tyCode (s := .HL)) Rules.Inhab := family_hard hl
theorem cdz_hard : Hard (tyCode (s := .CDZ)) Rules.Inhab := family_hard cdz
theorem dhm_hard : Hard (tyCode (s := .DHM)) Rules.Inhab := family_hard dhm

theorem dyadic_undecidable : NoMachine dyCode NatDyad.Valid := dyadic_hard.noMachine

theorem inhabitation_undecidable :
    NoMachine (tyCode (s := .HL)) Rules.Inhab ∧
    NoMachine (tyCode (s := .CDZ)) Rules.Inhab ∧
    NoMachine (tyCode (s := .DHM)) Rules.Inhab :=
  ⟨hl_hard.noMachine,cdz_hard.noMachine,dhm_hard.noMachine⟩

theorem restricted_undecidable {s : Rules.Sys} (z : Kit s) :
    NoMachine (fun a : Restricted s => tyCode a.val) (fun a => Rules.Inhab a.val) :=
  (restricted_hard z).noMachine

theorem full_neg {s : Rules.Sys} (z : Kit s) :
    NoNegative (tyCode (s := s)) Rules.Inhab :=
  (full_program z).noNegative

theorem restricted_neg {s : Rules.Sys} (z : Kit s) :
    NoNegative (fun a : {A : Rules.Ty s // ∃ c, A = .arr c .w ∧ Shape c} =>
      tyCode a.val) (fun a => Rules.Inhab a.val) :=
  (restricted_program z).noNegative

theorem bare_neg {s : Rules.Sys} (z : Kit s) :
    NoNegative (fun a : {A : Rules.Ty s // ∃ c, A = .arr c .w ∧ Shape c} =>
      tyCode a.val) (fun a => Plain a.val) :=
  (family_program z Plain (fun _ => id) (fun _ => Plain.inhab)).noNegative

end FrontierResearch.Computability
