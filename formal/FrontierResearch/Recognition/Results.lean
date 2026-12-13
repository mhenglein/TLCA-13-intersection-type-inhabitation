import FrontierResearch.Recognition.Controls
import FrontierResearch.Recognition.Curry
import FrontierResearch.Recognition.RecursiveRegular
import FrontierResearch.Computability.Negative

namespace FrontierResearch.Recognition
open Computability Family

/-- The positive algorithm returns a term. The lower bound ranges over partial
    tape machines on serialized inputs. -/
theorem classification {s} (z : Kit s) :
    (∀ A : Rules.Ty s, (∃ m, search .full A = some m) ↔ Rules.Inhab A) ∧
    NoNegative (tyCode (s := s)) Rules.Inhab :=
  ⟨search_iff, full_neg z⟩

namespace Curry
open Recursive.Syntax Tree

def unfolding {i} (d : Regular.Table i) : Conversion (Regular.TreeEq d) :=
  ⟨fun A B _ => RecursiveRegular.equal d A B, by
    intro A B
    exact ⟨fun ⟨_,h⟩ => (RecursiveRegular.equal_iff d A B).mp h,
      fun h => ⟨leaf, (RecursiveRegular.equal_iff d A B).mpr h⟩⟩⟩

theorem unfolding_iff {i} (d : Regular.Table i) (A : Ty) :
    (∃ m, run (fun _ => True) (unfolding d) A = some m) ↔ Closed (Regular.TreeEq d) A :=
  run_all (unfolding d) A

/-- Values outside the finite table header cannot affect success. -/
theorem same_header (d e : TableInput) (h : tableHeader d = tableHeader e) (A : Ty) :
    (∃ m, run (fun _ => True) (unfolding d.2) A = some m) ↔
    (∃ m, run (fun _ => True) (unfolding e.2) A = some m) := by
  rw [unfolding_iff, unfolding_iff, (header_faithful d e h).2]

open TwoNames

/-- Check a genuine equation, both endpoints and the alphabet of the typing. -/
theorem ground_control :
    let cert := fork 0 (rawCode a) (rawCode aBody)
    let idA := fork 1 (rawCode a) (fork 0 leaf leaf)
    (ground equations).test a aBody cert = true ∧
    (ground equations).test b aBody cert = false ∧
    (ground []).test a aBody cert = false ∧
    (verify (fun i => i = 0) (ground equations) [] idA).map Line.term = some Rules.ident ∧
    verify (fun i => i = 1) (ground equations) [] idA = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Curry
end FrontierResearch.Recognition
