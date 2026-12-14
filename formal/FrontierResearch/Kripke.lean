import FrontierResearch.Projections
import FrontierResearch.Reflection

namespace FrontierResearch.Kripke
open Rules Ty Sys Transfer
open Reflection (step)

variable {s : Sys}

structure Base (s : Sys) where
  p : s ≠ Sc
  o : s ≠ HR
  U : Ty s
  hl : s = HL ∨ s = CDZ → U = phi p
  sc : ∀ u : Universal s, s = Sc ∨ s = DHM → U = top u
  above : Sub w U

variable (z : Base s)

def Later (a : Ty Sc) (X : Ty s) := Projections.R a (erase X)

theorem scOther : Sc ≠ HR := by intro h; cases h

include z in
theorem laterRight {X Y : Ty s} (A : Ty Sc) (u : Sub X Y) :
    Later A X → Later A Y := by
  intro h
  apply (Projections.swap ..).mpr
  exact Projections.mono scOther ((toScott z.o).sub u) A ((Projections.swap ..).mp h)

/-- Applying now needs an argument which also passes at the later world. -/
def R (U : Ty s) : Ty Sc → Ty s → Prop
  | top _ | phi _ => fun _ => True
  | w => Full
  | meet a b => fun X => R U a X ∧ R U b X
  | arr a b => step U (fun X => R U a X ∧ Later a X) (R U b)

variable {U X Y : Ty s} {A B : Ty Sc}

section
-- As in Reflection, compare the recursors directly.
set_option smartUnfolding false

private abbrev nowAndLater (a : Ty Sc) (X : Ty s) (P : Prop) := P ∧ Later a X

theorem split (A : Ty Sc) (X Y : Ty s) :
    R U A (meet X Y) ↔ R U A X ∧ R U A Y :=
  Reflection.Shared.split (U := U) nowAndLater A X Y

theorem unrestricted (u : Universal s) (A : Ty Sc) : R U A (top u) :=
  Reflection.Shared.unrestricted (U := U) nowAndLater u A

include z in
theorem right (A : Ty Sc) {X Y : Ty s} (d : Sub X Y) : R z.U A X → R z.U A Y :=
  Reflection.Shared.right nowAndLater z.p z.o z.above z.hl z.sc
    (fun v f h => ⟨f h.1,laterRight z _ v h.2⟩) A d

theorem unfold (u : Universal Sc) (X : Ty s) :
    R U (arr (top u) w) X ↔ R U w X := by
  induction X with
  | meet _ _ f g => rw [split,split,f,g]
  | _ => simp [R,step,Full,Later,Projections.topAll] <;> rfl

theorem left (U : Ty s) (d : Sub A B) (X : Ty s) : R U A X → R U B X :=
  Reflection.Shared.left nowAndLater U unfold
    (fun v f h => ⟨f h.1,Projections.mono scOther v _ h.2⟩) d X

def Related (U : Ty s) (Γ : List (Ty Sc)) (Δ : List (Ty s)) :=
  ∀ (i : Nat) A B, Γ[i]? = some A → Δ[i]? = some B → R U A B ∧ Later A B

theorem future {Γ Δ m} (d : Has Γ m A) (e : Has Δ m X)
    (h : Related z.U Γ Δ) : Later A X := by
  apply Projections.paired scOther d ((toScott z.o).typed e)
  intro i a b v e
  change (Δ.map erase)[i]? = some b at e
  rw [List.getElem?_map] at e
  cases g : Δ[i]? with
  | none => simp [g] at e
  | some y =>
    rw [g] at e
    cases Option.some.inj e
    exact (h i a y v g).2

theorem paired {Γ Δ m} (d : Has Γ m A) (e : Has Δ m X)
    (h : Related z.U Γ Δ) : R z.U A X :=
  Reflection.Shared.paired nowAndLater (right z) (left z.U) (fun h => h.1)
    (fun a b h r => ⟨r,future z a b h⟩) d e h

theorem pairedFamily (xs : List (Ty s)) {Γ Δ m} (d : Has Γ m A)
    (e : Has Δ m (xs.foldr meet X)) (h : Related z.U Γ Δ) :
    R z.U A X ∧ ∀ Y ∈ xs, R z.U A Y :=
  (Reflection.Shared.family (U := z.U) nowAndLater A xs X).mp (paired z d e h)

end

def peirce (g : Ty s) : Ty s := arr (arr (arr g w) g) g

theorem single_w (s : Sys) : Inhab (peirce (w (s := s))) :=
  ⟨.lam (.app (.var 0) ident),⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩,
    .lam (.app (.var rfl) (identity _ w))⟩

theorem single_p (p : s ≠ Sc) : Inhab (peirce (phi p)) :=
  ⟨.lam ident,Nat.zero_lt_succ 1,
    .lam (identity_phi _ p)⟩

theorem obstruction : ¬ Inhab (meet (peirce w) (peirce (phi z.p))) := by
  rintro ⟨m,_,d⟩
  have a : Has [] m (peirce (w (s := Sc))) := (toScott z.o).typed (Has.sub d .left)
  have h := (pairedFamily z [peirce w] a d (by intro i V W h; simp at h)).1
  have laterArg : ¬ Later (arr w w) (arr (phi z.p) w) := by
    simp [Later,erase,Projections.R]
    exact (Projections.swap ..).mpr (Projections.topAll _ _)
  have laterFn : Later (arr (arr w w) w) (arr (arr (phi z.p) w) (phi z.p)) := by
    change Projections.R (arr (arr w w) w) (arr _ _)
    rw [Projections.R]
    exact fun _ => (Projections.swap ..).mpr (Projections.topAll _ _)
  exact h ⟨fun u => False.elim (laterArg u.2),laterFn⟩

def hl : Base HL :=
  ⟨(by intro e; cases e),(by intro e; cases e),phi (by intro e; cases e),
   fun _ => rfl,(fun u => False.elim u),.wPhi (by intro e; cases e)⟩
def cdz : Base CDZ :=
  ⟨(by intro e; cases e),(by intro e; cases e),phi (by intro e; cases e),
   fun _ => rfl,(by intro u; rintro (e|e) <;> cases e),.wPhi (by intro e; cases e)⟩
def dhm : Base DHM :=
  ⟨(by intro e; cases e),(by intro e; cases e),top trivial,
   (by rintro (e|e) <;> cases e),fun _ _ => rfl,.greatest (show Universal DHM from trivial)⟩

theorem three :
    ¬ Inhab (meet (peirce w) (peirce (phi hl.p))) ∧
    ¬ Inhab (meet (peirce w) (peirce (phi cdz.p))) ∧
    ¬ Inhab (meet (peirce w) (peirce (phi dhm.p))) :=
  ⟨obstruction hl,obstruction cdz,obstruction dhm⟩

end FrontierResearch.Kripke
