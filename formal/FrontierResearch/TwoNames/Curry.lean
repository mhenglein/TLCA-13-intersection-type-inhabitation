import FrontierResearch.Family.Reduction
import FrontierResearch.OneAtom.Alphabet
import FrontierResearch.TwoNames.Equations

namespace FrontierResearch.TwoNames
open Recursive.Syntax Family
open Rules (Tm Has)

/-- The positive direction needs only bare assignment. -/
theorem valid_plain {s} (z : Kit s) (A : Dyad 0) (v : A.Valid) :
    Plain (problem z A) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨o,h⟩ := extract_plain z (A := A.counter) bad
  obtain ⟨p,ne,c⟩ := (Dyad.counter_iff ..).mp h
  exact c (v _ ne _)

def write : H → Ty
  | .w => a
  | .phi _ => b
  | .top u => False.elim u
  | .arr A B => .arr (write A) (write B)
  | .meet A B => .meet (write A) (write B)

theorem alphabet (A : H) : Old 2 (write A) := by
  induction A with
  | w => exact Nat.zero_lt_succ 1
  | phi _ => exact Nat.lt_succ_self 1
  | top u => cases u
  | arr _ _ f g | meet _ _ f g => exact ⟨f,g⟩

theorem read_write (A : H) : read (write A) = A := by
  induction A with
  | w | phi _ => rfl
  | top u => cases u
  | arr _ _ f g | meet _ _ f g => simp only [write,read,f,g]

abbrev Two (i : Nat) := i < 2
variable {R : OneAtom.Relation} {m : Tm}

theorem toCurry {Γ} {A : H} (d : Bare Γ m A) :
    OneAtom.Local Two R (Γ.map write) m (write A) := by
  induction d with
  | var i => exact .var (by rw [List.getElem?_map,i]; rfl) (alphabet _)
  | lam _ f => exact .lam (alphabet _) f
  | app _ _ f g => exact .app f g
  | both _ _ f g => exact .both f g
  | left _ f => exact .left f
  | right _ f => exact .right f

def Sound (R : OneAtom.Relation) :=
  ∀ {X Y}, R X Y → Rules.Sub (read X) (read Y)

theorem fromCurry (h : Sound R) {Γ A} (d : Der R Γ m A) :
    Has (Γ.map read) m (read A) := by
  induction d with
  | var i => exact .var (by rw [List.getElem?_map,i]; rfl)
  | lam _ f => exact .lam f
  | app _ _ f g => exact .app f g
  | both _ _ f g => exact .both f g
  | left _ f => exact .sub f .left
  | right _ f => exact .sub f .right
  | conv _ e f => exact .sub f (h e)

def target (A : Dyad 0) : Ty := write (problem hl A)

theorem input (A : Dyad 0) : Old 2 (target A) := alphabet _

theorem forward (A : Dyad 0) (d : A.Valid) : OneAtom.InAlphabet Two R (target A) := by
  obtain ⟨t,c,k⟩ := valid_plain hl A d
  exact ⟨t,c,toCurry k⟩

theorem reflect (h : Sound R) (A : Dyad 0) (d : Closed R (target A)) : A.Valid := by
  obtain ⟨t,c,k⟩ := d
  have u := fromCurry h k
  rw [target,read_write] at u
  exact (hl_iff A).mpr ⟨t,c,u⟩

theorem reduction (h : Sound R) (A : Dyad 0) :
    A.Valid ↔ OneAtom.InAlphabet Two R (target A) := by
  refine ⟨forward A,?_⟩
  rintro ⟨m,c,d⟩
  exact reflect h A ⟨m,c,OneAtom.forget (fun _ _ => id) d⟩

theorem unrestricted (h : Sound R) (A : Dyad 0) :
    A.Valid ↔ Closed R (target A) := by
  refine ⟨?_,reflect h A⟩
  intro d
  obtain ⟨m,c,k⟩ := forward (R := R) A d
  exact ⟨m,c,OneAtom.forget (fun _ _ => id) k⟩

theorem ordinary (A : Dyad 0) :
    A.Valid ↔ OneAtom.InAlphabet Two Eq (target A) :=
  reduction (by intro X Y e; cases e; exact .refl) A

theorem ground_iff (A : Dyad 0) :
    A.Valid ↔ OneAtom.InAlphabet Two (Eqv equations) (target A) :=
  reduction (fun e => (ground e).1) A

theorem trees_iff (A : Dyad 0) :
    A.Valid ↔ OneAtom.InAlphabet Two tree (target A) :=
  reduction (fun e => (tree_sound e).1) A

theorem no_conversion (A : Dyad 0) :
    A.Valid ↔ OneAtom.InAlphabet Two (fun _ _ => False) (target A) :=
  reduction (fun e => False.elim e) A

theorem positive :
    OneAtom.InAlphabet Two (fun _ _ => False) (target Controls.tautology) :=
  forward _ (fun _ _ _ _ h => h)

theorem negative :
    (¬ Closed (Eqv equations) (target Controls.symmetry)) ∧
    (¬ Closed tree (target Controls.symmetry)) :=
  ⟨fun d => Controls.asymmetric (reflect (R := Eqv equations) (fun e => (ground e).1) _ d),
   fun d => Controls.asymmetric (reflect (R := tree) (fun e => (tree_sound e).1) _ d)⟩

end FrontierResearch.TwoNames
