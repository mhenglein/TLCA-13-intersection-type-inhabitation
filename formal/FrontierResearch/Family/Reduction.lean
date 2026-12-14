import FrontierResearch.Family.Markers
import FrontierResearch.Family.Assignment
import FrontierResearch.Family.Compile

namespace FrontierResearch.Family
open Rules Sys

variable {s : Sys} (z : Kit s) {A : Dyad 0}

/-- Failure of even the six-rule judgment would give a counterexample graph. -/
theorem valid_plain (B : Dyad 0) (v : B.Valid) : Plain (problem z B) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨o,h⟩ := extract_plain z (A := B.counter) bad
  obtain ⟨p,ne,c⟩ := (Dyad.counter_iff ..).mp h
  exact c (v _ ne _)

theorem valid_inhab (v : A.Valid) : Inhab (problem z A) :=
  (valid_plain z A v).inhab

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

namespace Controls

def testBoth : Form := .gate true (.test (.var 0)) (.test (.var 0))

/-- On the φ branch, the identity serves as both arguments. -/
theorem worked :
    Has [] (.lam (.app (.app (.var 0) ident) ident)) (target z testBoth) := by
  let X := testBoth.ty z (fun _ => false)
  have idP := identity_phi [X] z.p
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

theorem plain_iff (B : Dyad 0) : B.Valid ↔ Plain (problem z B) :=
  ⟨valid_plain z B, fun d => (reduction z B).mpr d.inhab⟩

/-- Pick the HL derivation once. All its intermediate types use just ω and φ.
    Relabelling the proof into CDZ and DHM leaves the term unchanged. -/
theorem common_witness (B : Dyad 0) :
    B.Valid ↔ ∃ m, Scoped 0 m ∧ ∀ {t : Sys} (y : Kit t), Bare [] m (problem y B) := by
  constructor
  · intro v
    obtain ⟨m,c,d⟩ := valid_plain hl B v
    refine ⟨m,c,fun {t} y => ?_⟩
    have e := d.replace .w (.phi y.p)
    simpa only [List.map_nil,problem,target,replace,replace_ty y hl] using e
  · rintro ⟨m,c,d⟩
    exact (plain_iff hl B).mpr ⟨m,c,d hl⟩

theorem hl_iff (B : Dyad 0) : B.Valid ↔ Inhab (problem hl B) := reduction hl B
theorem cdz_iff (B : Dyad 0) : B.Valid ↔ Inhab (problem cdz B) := reduction cdz B
theorem dhm_iff (B : Dyad 0) : B.Valid ↔ Inhab (problem dhm B) := reduction dhm B

theorem Controls.negative : ¬ Inhab (problem z Controls.symmetry) :=
  fun h => Controls.asymmetric ((reduction z _).mpr h)

end FrontierResearch.Family

namespace FrontierResearch.Family.Closure.NatDyad

theorem family_iff {s : Rules.Sys} (z : Kit s) (A : NatDyad) :
    NatDyad.Valid A ↔ Rules.Inhab (problem z (NatDyad.closed A)) := by
  exact (NatDyad.valid_iff_closed A).trans (Family.reduction z _)

theorem hl_iff (A : NatDyad) :
    NatDyad.Valid A ↔ Rules.Inhab (problem hl (NatDyad.closed A)) :=
  family_iff hl A

theorem cdz_iff (A : NatDyad) :
    NatDyad.Valid A ↔ Rules.Inhab (problem cdz (NatDyad.closed A)) :=
  family_iff cdz A

theorem dhm_iff (A : NatDyad) :
    NatDyad.Valid A ↔ Rules.Inhab (problem dhm (NatDyad.closed A)) :=
  family_iff dhm A

/-- The effective part of the lower bound. Any supplied Boolean checker
    for the chosen system would give this checker for assignment validity.
    The hypothesis below says what it computes, not that it exists. -/
def viaInhab {s : Rules.Sys} (z : Kit s) (check : Rules.Ty s → Bool) (A : NatDyad) : Bool :=
  check (problem z A.closed)

theorem viaInhab_correct {s : Rules.Sys} (z : Kit s) (check : Rules.Ty s → Bool)
    (ok : ∀ T, check T = true ↔ Rules.Inhab T) (A : NatDyad) :
    viaInhab z check A = true ↔ A.Valid :=
  (ok _).trans (family_iff z A).symm

end FrontierResearch.Family.Closure.NatDyad
