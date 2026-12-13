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

theorem split (A : Ty Sc) (X Y : Ty s) :
    R U A (meet X Y) ↔ R U A X ∧ R U A Y := by
  induction A with
  | meet _ _ f g =>
    simp only [R,f,g]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩,
           fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩⟩
  | top _ | phi _ => simp [R]
  | _ => rfl

theorem unrestricted (u : Universal s) (A : Ty Sc) : R U A (top u) := by
  induction A with
  | meet _ _ i j => exact ⟨i,j⟩
  | _ => exact True.intro

include z in
theorem right (A : Ty Sc) {X Y : Ty s} (d : Sub X Y) : R z.U A X → R z.U A Y := by
  induction A generalizing X Y with
  | top _ | phi _ => exact id
  | w => exact full_sub d
  | meet _ _ f g => exact fun h => ⟨f d h.1,g d h.2⟩
  | arr a b f g =>
    induction d with
    | refl => exact id
    | trans _ _ i j => exact fun h => j (i h)
    | left => exact fun h => h.1
    | right => exact fun h => h.2
    | pair _ _ i j => exact fun h => ⟨i h,j h⟩
    | variance x y _ _ => exact fun h k => g y (h ⟨f x k.1,laterRight z a x k.2⟩)
    | dist => exact fun h k => (split ..).mpr ⟨h.1 k,h.2 k⟩
    | greatest _ => exact fun _ => True.intro
    | etaTop u => exact fun _ _ => unrestricted u _
    | wPhi p => exact fun h k => g (.wPhi p) (h ⟨f z.above k.1,laterRight z a z.above k.2⟩)
    | phiIn _ | phiOut _ => exact id
    | hlIn _ e | hlOut _ e => rw [z.hl e]; exact id
    | scIn u e | scOut u e => rw [z.sc u e]; exact id
    | iIn _ e | iOut _ e => exact False.elim (z.o e)

theorem unfold (u : Universal Sc) (X : Ty s) :
    R U (arr (top u) w) X ↔ R U w X := by
  induction X with
  | meet _ _ f g => rw [split,split,f,g]
  | _ => simp [R,step,Full,Later,Projections.topAll]

theorem left (U : Ty s) (d : Sub A B) (X : Ty s) : R U A X → R U B X := by
  induction d generalizing X with
  | refl => exact id
  | trans _ _ i j => exact fun h => j _ (i _ h)
  | left => exact fun h => h.1
  | right => exact fun h => h.2
  | pair _ _ i j => exact fun h => ⟨i _ h,j _ h⟩
  | variance d _ f g =>
    induction X with
    | top _ => exact id
    | meet _ _ i j => exact fun h => ⟨i h.1,j h.2⟩
    | _ => exact fun h k => g _ (h ⟨f _ k.1, Projections.mono scOther d _ k.2⟩)
  | dist =>
    induction X with
    | top _ => exact fun _ => True.intro
    | meet _ _ i j =>
      exact fun h => ⟨i ⟨h.1.1,h.2.1⟩,j ⟨h.1.2,h.2.2⟩⟩
    | _ => exact fun h k => ⟨h.1 k,h.2 k⟩
  | greatest _ => exact fun _ => True.intro
  | etaTop _ =>
    induction X with
    | meet _ _ i j => exact fun h => ⟨i h,j h⟩
    | top _ => exact id
    | _ => exact fun _ _ => True.intro
  | scIn u _ => exact (unfold u X).mp
  | scOut u _ => exact (unfold u X).mpr
  | iIn p _ | iOut p _ | hlIn p _ | hlOut p _ | wPhi p | phiIn p | phiOut p =>
    exact False.elim (p rfl)

private inductive Intro : List (Ty s) → Tm → Ty s → Prop where
  | var : Γ[i]? = some V → Intro Γ (.var i) V
  | lam : Has (V :: Γ) m D → Intro Γ (.lam m) (arr V D)
  | app : Has Γ m (arr V D) → Has Γ n V → Intro Γ (.app m n) D

private theorem second {Γ m} (d : Has Γ m X)
    (h : ∀ Y, Intro Γ m Y → R z.U A Y) : R z.U A X := by
  induction d with
  | var e => exact h _ (.var e)
  | lam f _ => exact h _ (.lam f)
  | app f x _ _ => exact h _ (.app f x)
  | both _ _ p q => exact (split ..).mpr ⟨p h,q h⟩
  | sub _ u p => exact right z _ u (p h)
  | any u => exact unrestricted u _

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
    (h : Related z.U Γ Δ) : R z.U A X := by
  induction d generalizing Δ X with
  | var v =>
    apply second z e
    intro Y g
    cases g with
    | var t => exact (h _ _ _ v t).1
  | lam _ ih =>
    apply second z e
    intro Y g
    cases g with
    | lam t =>
      intro a
      apply ih t
      intro i V W u v
      cases i with
      | zero =>
        have x := Option.some.inj u
        have y := Option.some.inj v
        cases x; cases y; exact a
      | succ j => exact h j V W u v
  | app _ arg f x =>
    apply second z e
    intro Y g
    cases g with
    | app p q => exact f p h ⟨x q h,future z arg q h⟩
  | both _ _ f g => exact ⟨f e h,g e h⟩
  | sub _ u p => exact left _ u _ (p e h)
  | any _ => exact True.intro


def peirce (g : Ty s) : Ty s := arr (arr (arr g w) g) g

theorem single_w (s : Sys) : Inhab (peirce (w (s := s))) :=
  ⟨.lam (.app (.var 0) ident),⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩,
    .lam (.app (.var rfl) (identity _ w))⟩

theorem single_p (p : s ≠ Sc) : Inhab (peirce (phi p)) :=
  ⟨.lam ident,Nat.zero_lt_succ 1,
    .lam (.sub (.lam (.sub (.var rfl) (.wPhi p))) (.phiIn p))⟩

theorem obstruction : ¬ Inhab (meet (peirce w) (peirce (phi z.p))) := by
  rintro ⟨m,_,d⟩
  have a : Has [] m (peirce (w (s := Sc))) := (toScott z.o).typed (Has.sub d .left)
  have b : Has [] m (peirce (phi z.p)) := .sub d .right
  have h := paired z a b (by intro i V W h; simp at h)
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
