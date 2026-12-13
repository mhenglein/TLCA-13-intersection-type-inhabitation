import FrontierResearch.Family.Markers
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

/-- Every non-atomic test is a choice between two pairs of premises. -/
inductive Shape : Ty s → Prop where
  | low : Shape .w
  | high (p : s ≠ Sc) : Shape (.phi p)
  | choice : Shape B → Shape C → Shape D → Shape E →
      Shape (.meet (.arr B (.arr C .w)) (.arr D (.arr E .w)))

theorem image (B : Form) (ρ : Nat → Bool) : Shape (B.ty z ρ) := by
  induction B generalizing ρ with
  | test e =>
    rw [Form.ty]; split
    · exact .low
    · exact .high z.p
  | gate b B C f g =>
    exact .choice (f _) (g _) (f _) (g _)

theorem restricted (B : Dyad 0) : ∃ C, problem z B = .arr C .w ∧ Shape C :=
  ⟨_,rfl,image z B.counter _⟩

namespace Controls

def testBoth : Form := .gate true (.test (.var 0)) (.test (.var 0))

/-- On the φ branch, the identity serves as both arguments. -/
theorem worked :
    Has [] (.lam (.app (.app (.var 0) ident) ident)) (target z testBoth) := by
  let X := testBoth.ty z (fun _ => false)
  have idP : Has [X] ident (Ty.phi z.p) :=
    .sub (.lam (.sub (.var rfl) (.wPhi z.p))) (.phiIn z.p)
  have op : Has [X] (.var 0) (.arr (.phi z.p) (.arr (.phi z.p) .w)) :=
    .sub (Has.var (A := X) rfl) .right
  exact .lam (.app (.app op idP) idP)

theorem worked_closed : Inhab (target z testBoth) :=
  ⟨.lam (.app (.app (.var 0) ident) ident),
    ⟨⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩,Nat.zero_lt_succ _⟩,worked z⟩

/-- All loops imply themselves. -/
def tautology : Dyad 0 := .all (.imp (.rel 0 0) (.rel 0 0))

theorem positive : Inhab (problem z tautology) :=
  valid_inhab z (fun _ _ _ _ h => h)

/-- Directed edges need not be symmetric. -/
def symmetry : Dyad 0 := .all (.all (.imp (.rel 1 0) (.rel 0 1)))

theorem asymmetric : ¬ symmetry.Valid := by
  intro h
  have u := h Bool ⟨false⟩ (fun x y => x = false ∧ y = true)
  have e : true = false ∧ false = true := u false true ⟨rfl,rfl⟩
  exact Bool.noConfusion e.1

end Controls

/-- The construction depends on the input sentence only.
    Graphs here include all nonempty domains, arbitrary edges and loops. -/
theorem reduction (B : Dyad 0) : B.Valid ↔ Inhab (problem z B) := by
  refine ⟨valid_inhab z,?_⟩
  intro t V h R
  obtain ⟨I,g,p,d⟩ := realize R h
  exact represented z h d t

theorem hl_iff (B : Dyad 0) : B.Valid ↔ Inhab (problem hl B) := reduction hl B
theorem cdz_iff (B : Dyad 0) : B.Valid ↔ Inhab (problem cdz B) := reduction cdz B
theorem dhm_iff (B : Dyad 0) : B.Valid ↔ Inhab (problem dhm B) := reduction dhm B

theorem Controls.negative : ¬ Inhab (problem z Controls.symmetry) :=
  fun h => Controls.asymmetric ((reduction z _).mpr h)

end FrontierResearch.Family
