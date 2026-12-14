import FrontierResearch.Transfer

namespace FrontierResearch.Reflection
open Rules Ty Sys Transfer

variable {s : Sys}

/-- Domain of the arrow equal to ω in the right-hand system. -/
structure Base (s : Sys) where
  p : s ≠ Sc
  u : Universal s
  o : s ≠ HR
  U : Ty s
  hl : s = HL ∨ s = CDZ → U = phi p
  sc : s = Sc ∨ s = DHM → U = top u
  above : Sub w U

variable (z : Base s)

def step (U : Ty s) (P Q : Ty s → Prop) : Ty s → Prop
  | top _ => True
  | w => P U → Q w
  | phi p => P w → Q (phi p)
  | arr c d => P c → Q d
  | meet c d => step U P Q c ∧ step U P Q d

def R (U : Ty s) : Ty Sc → Ty s → Prop
  | top _ | phi _ => fun _ => True
  | w => Full
  | meet a b => fun X => R U a X ∧ R U b X
  | arr a b => step U (R U a) (R U b)

variable {U X Y : Ty s} {A B : Ty Sc}

namespace Shared

variable (F : Ty Sc → Ty s → Prop → Prop)

/-- F sets the arrow premise from both inputs and their current test. -/
def R (U : Ty s) : Ty Sc → Ty s → Prop
  | top _ | phi _ => fun _ => True
  | w => Full
  | meet a b => fun X => R U a X ∧ R U b X
  | arr a b => step U (fun X => F a X (R U a X)) (R U b)

theorem split (A : Ty Sc) (X Y : Ty s) :
    R F U A (meet X Y) ↔ R F U A X ∧ R F U A Y := by
  induction A with
  | meet _ _ f g =>
    simp only [R,f,g]
    exact and_and_and_comm
  | top _ | phi _ => simp [R]
  | _ => rfl

theorem unrestricted (u : Universal s) (A : Ty Sc) : R F U A (top u) := by
  induction A with
  | meet _ _ i j => exact ⟨i,j⟩
  | _ => exact True.intro

/-- The final component X makes this a nonempty meet even in systems without Ω. -/
theorem family (A : Ty Sc) (xs : List (Ty s)) (X : Ty s) :
    R F U A (xs.foldr meet X) ↔ R F U A X ∧ ∀ Y ∈ xs, R F U A Y := by
  induction xs with
  | nil => exact ⟨fun h => ⟨h,nofun⟩,And.left⟩
  | cons Y ys ih => simp only [List.foldr, split, ih, List.forall_mem_cons, and_left_comm]

theorem right (p : s ≠ Sc) (o : s ≠ HR) (above : Sub w U)
    (hl : s = HL ∨ s = CDZ → U = phi p)
    (sc : ∀ u : Universal s, s = Sc ∨ s = DHM → U = top u)
    (map : ∀ {a X Y P Q}, Sub X Y → (P → Q) → F a X P → F a Y Q)
    (A : Ty Sc) {X Y : Ty s} (d : Sub X Y) : R F U A X → R F U A Y := by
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
    | variance x y _ _ => exact fun h k => g y (h (map x (f x) k))
    | dist => exact fun h k => (split F ..).mpr ⟨h.1 k,h.2 k⟩
    | greatest _ => exact fun _ => True.intro
    | etaTop u => exact fun _ _ => unrestricted F u _
    | wPhi p => exact fun h k => g (.wPhi p) (h (map above (f above) k))
    | phiIn _ | phiOut _ => exact id
    | hlIn _ e | hlOut _ e => rw [hl e]; exact id
    | scIn u e | scOut u e => rw [sc u e]; exact id
    | iIn _ e | iOut _ e => exact False.elim (o e)

theorem left (U : Ty s)
    (unfold : ∀ u X, R F U (arr (top u) w) X ↔ R F U w X)
    (map : ∀ {a b X P Q}, Sub a b → (P → Q) → F a X P → F b X Q)
    (d : Sub A B) (X : Ty s) : R F U A X → R F U B X := by
  induction d generalizing X with
  | refl => exact id
  | trans _ _ i j => exact fun h => j _ (i _ h)
  | left => exact fun h => h.1
  | right => exact fun h => h.2
  | pair _ _ i j => exact fun h => ⟨i _ h,j _ h⟩
  | variance v _ f g =>
    induction X with
    | top _ => exact id
    | meet _ _ i j => exact fun h => ⟨i h.1,j h.2⟩
    | _ => exact fun h k => g _ (h (map v (f _) k))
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

variable (up : ∀ a {x y : Ty s}, Sub x y → R F U a x → R F U a y)

include up in
private theorem second {Γ m} (d : Has Γ m X)
    (h : ∀ Y, Intro Γ m Y → R F U A Y) : R F U A X := by
  induction d with
  | var e => exact h _ (.var e)
  | lam f _ => exact h _ (.lam f)
  | app f x _ _ => exact h _ (.app f x)
  | both _ _ p q => exact (split F ..).mpr ⟨p h,q h⟩
  | sub _ u p => exact up _ u (p h)
  | any u => exact unrestricted F u _

def Related (U : Ty s) (Γ : List (Ty Sc)) (Δ : List (Ty s)) :=
  ∀ (i : Nat) A B, Γ[i]? = some A → Δ[i]? = some B → F A B (R F U A B)

include up in
/-- Lookup projects the current test. Application supplies the full premise
    for the very same operand in both derivations. -/
theorem paired
    (left : ∀ {a b : Ty Sc}, Sub a b → ∀ X, R F U a X → R F U b X)
    (project : ∀ {a X P}, F a X P → P)
    (supply : ∀ {Γ Δ m a X}, Has Γ m a → Has Δ m X → Related F U Γ Δ →
      R F U a X → F a X (R F U a X))
    {Γ Δ m} (d : Has Γ m A) (e : Has Δ m X)
    (h : Related F U Γ Δ) : R F U A X := by
  induction d generalizing Δ X with
  | var v => exact second F up e fun
    | _, .var t => project (h _ _ _ v t)
  | lam _ ih => exact second F up e fun
    | _, .lam t => fun a => ih t fun
      | 0, _, _, u, v => by cases u; cases v; exact a
      | i+1, V, W, u, v => h i V W u v
  | app _ arg f x => exact second F up e fun
    | _, .app p q => f p h (supply arg q h (x q h))
  | both _ _ f g => exact ⟨f e h,g e h⟩
  | sub _ u p => exact left u _ (p e h)
  | any _ => exact True.intro

end Shared

section
-- Compare the recursors directly even when the left type is a variable.
set_option smartUnfolding false

private abbrev plain (_ : Ty Sc) (_ : Ty s) (P : Prop) := P

theorem split (A : Ty Sc) (X Y : Ty s) :
    R U A (meet X Y) ↔ R U A X ∧ R U A Y :=
  Shared.split (U := U) plain A X Y

theorem unrestricted (u : Universal s) (A : Ty Sc) : R U A (top u) :=
  Shared.unrestricted (U := U) plain u A

include z in
theorem right (A : Ty Sc) {X Y : Ty s} (d : Sub X Y) : R z.U A X → R z.U A Y :=
  Shared.right plain z.p z.o z.above z.hl (fun _ => z.sc) (fun _ f => f) A d

theorem unfold (u : Universal Sc) (X : Ty s) :
    R U (arr (top u) w) X ↔ R U w X := by
  induction X with
  | meet _ _ f g => rw [split,split,f,g]
  | _ => simp [R,step,Full] <;> rfl

theorem left (U : Ty s) (d : Sub A B) (X : Ty s) : R U A X → R U B X :=
  Shared.left plain U unfold (fun _ f => f) d X

def Related (U : Ty s) (Γ : List (Ty Sc)) (Δ : List (Ty s)) :=
  ∀ (i : Nat) A B, Γ[i]? = some A → Δ[i]? = some B → R U A B

theorem paired {Γ Δ m} (d : Has Γ m A) (e : Has Δ m X)
    (h : Related z.U Γ Δ) : R z.U A X :=
  Shared.paired plain (right z) (left z.U) (fun h => h) (fun _ _ _ r => r) d e h

theorem pairedFamily (xs : List (Ty s)) {Γ Δ m} (d : Has Γ m A)
    (e : Has Δ m (xs.foldr meet X)) (h : Related z.U Γ Δ) :
    R z.U A X ∧ ∀ Y ∈ xs, R z.U A Y :=
  (Shared.family (U := z.U) plain A xs X).mp (paired z d e h)

end

def first (s : Sys) : Ty s := arr (arr w w) (arr w w)
def target (z : Base s) (X : Ty s) := meet (first s) (arr (phi z.p) (arr X (phi z.p)))
def applyTerm := Tm.lam (.lam (.app (.var 1) (.var 0)))

theorem ok : Scoped 0 applyTerm := by exact ⟨Nat.lt_succ_self 1,Nat.zero_lt_succ 1⟩

theorem works (s : Sys) : Has [] applyTerm (first s) :=
  .lam (.lam (.app (.var rfl) (.var rfl)))

theorem erased : Inhab (erase (target z (top z.u))) :=
  ⟨applyTerm,ok,.both (works Sc) (.lam (.lam (.any (show Universal Sc from trivial))))⟩

theorem restored : Inhab (target z w) :=
  ⟨applyTerm,ok,.both (works s) (.lam (.lam (.app (.sub (.var rfl) (.phiOut z.p)) (.var rfl))))⟩

theorem impossible : ¬ Inhab (target z (top z.u)) := by
  rintro ⟨m,_,d⟩
  have a : Has [] m (first Sc) := (toScott z.o).typed (Has.sub d .left)
  have r := (pairedFamily z [first s] a d (by intro i V W h; simp at h)).1
  exact r (fun h => h) True.intro

def cdz : Base CDZ :=
  ⟨(by intro e; cases e),trivial,(by intro e; cases e),phi (by intro e; cases e),
   fun _ => rfl,(by rintro (e|e) <;> cases e),.wPhi (by intro e; cases e)⟩

def dhm : Base DHM :=
  ⟨(by intro e; cases e),trivial,(by intro e; cases e),top trivial,
   (by rintro (e|e) <;> cases e),fun _ => rfl,.greatest (show Universal DHM from trivial)⟩

theorem both :
    (Inhab (erase (target cdz (top cdz.u))) ∧ ¬ Inhab (target cdz (top cdz.u))) ∧
    (Inhab (erase (target dhm (top dhm.u))) ∧ ¬ Inhab (target dhm (top dhm.u))) :=
  ⟨⟨erased cdz,impossible cdz⟩,⟨erased dhm,impossible dhm⟩⟩

end FrontierResearch.Reflection
