import FrontierResearch.Family.Graph
import FrontierResearch.Family.Compile

namespace FrontierResearch.Family
open Rules Sys

/-- Only this finite syntactic map is run on an input. -/
def problem {s : Sys} (z : Kit s) (A : Dyad 0) := target z A.counter

variable {s : Sys} (z : Kit s) {A : Dyad 0}

theorem valid_inhab (v : A.Valid) : Inhab (problem z A) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨o,h⟩ := extract z (A := A.counter) bad
  obtain ⟨p,ne,c⟩ := (Dyad.counter_iff ..).mp h
  exact c (v _ ne _)

theorem represented {V I : Type} {R : V → V → Prop} {g : Game I} {p : Params (I → Prop)}
    (h : Nonempty V) (d : Represents R g p) (t : Inhab (problem z A)) :
    Dyad.sat R A Fin.elim0 := by
  obtain ⟨f,onto,e⟩ := d
  obtain ⟨v⟩ := h
  obtain ⟨x,_⟩ := onto v
  apply (Dyad.pull (Q := Dyad.relation g.ops p) (R := R) f onto e A Fin.elim0 Fin.elim0
    (fun i => Fin.elim0 i)).mp
  apply Classical.byContradiction
  intro bad
  apply refute z (A := A.counter) g _ t
  exact (Dyad.counter_iff ..).mpr ⟨p,⟨x⟩,bad⟩

end FrontierResearch.Family
