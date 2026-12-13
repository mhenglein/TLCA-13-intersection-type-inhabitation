import FrontierResearch.Recursive.Conversion

namespace FrontierResearch.Recursive.Reduction
open Syntax Conversion
open Rules (Tm)

def height : Ty → Nat
  | .atom i => i+1
  | .arr A B | .meet A B => max (height A) (height B)

def cutoff : Equations → Nat
  | [] => 0
  | (A,B) :: E => max (max (height A) (height B)) (cutoff E)

theorem old_of_le {A : Ty} {b : Nat} (h : height A ≤ b) : Old b A := by
  induction A with
  | atom i => exact h
  | arr A B a d | meet A B a d =>
    exact ⟨a (Nat.le_trans (Nat.le_max_left _ _) h),d (Nat.le_trans (Nat.le_max_right _ _) h)⟩

theorem bounded (E : Equations) : Bounded (cutoff E) E := by
  suffices ∀ b, cutoff E ≤ b → Bounded b E from this _ (Nat.le_refl _)
  induction E with
  | nil => intro _ _ _ _ h; cases h
  | cons p E ih =>
    obtain ⟨A,B⟩ := p
    intro b h C D e
    change max (max (height A) (height B)) (cutoff E) ≤ b at h
    cases List.mem_cons.mp e with
    | inl eq =>
      cases eq
      have k := Nat.le_trans (Nat.le_max_left _ _) h
      exact ⟨old_of_le (Nat.le_trans (Nat.le_max_left _ _) k),
             old_of_le (Nat.le_trans (Nat.le_max_right _ _) k)⟩
    | inr l => exact ih b (Nat.le_trans (Nat.le_max_right _ _) h) _ _ l

def rename (f : Nat → Nat) : Ty → Ty
  | .atom i => .atom (f i)
  | .arr A B => .arr (rename f A) (rename f B)
  | .meet A B => .meet (rename f A) (rename f B)

theorem renameD (f : Nat → Nat) {Γ m A} (d : Der Eq Γ m A) :
    Der Eq (Γ.map (rename f)) m (rename f A) := by
  induction d with
  | var h => exact .var (by rw [List.getElem?_map,h]; rfl)
  | lam _ h => exact .lam h
  | app _ _ h k => exact .app h k
  | both _ _ h k => exact .both h k
  | left _ h => exact .left h
  | right _ h => exact .right h
  | conv _ e h => cases e; exact h

def shift (b : Nat) := rename (fun i => i+b)

theorem shifted (b : Nat) (A : Ty) : Clean b (shift b A) := by
  induction A with
  | atom i => exact Nat.le_add_left b i
  | arr _ _ a d | meet _ _ a d => exact ⟨a,d⟩

theorem unshift (b : Nat) (A : Ty) : rename (fun i => i-b) (shift b A) = A := by
  unfold shift
  induction A <;> simp [rename, *]

/-- An explicit many-one map for every fixed finite ground theory, cyclic or not. -/
theorem reduction (E : Equations) (A : Ty) :
    Closed Eq A ↔ Closed (Eqv E) (shift (cutoff E) A) := by
  rw [conservative (bounded E) (shifted _ _)]
  constructor
  · rintro ⟨m,s,d⟩
    exact ⟨m,s,renameD (fun i => i + cutoff E) d⟩
  · rintro ⟨m,s,d⟩
    have t := renameD (fun i => i - cutoff E) d
    rw [unshift] at t
    exact ⟨m,s,t⟩

/-- Disjointness matters. The equation r = r → a makes a inhabited. -/
def loopE : Equations := [(.atom 0,.arr (.atom 0) (.atom 1))]
def delta := Tm.lam (.app (.var 0) (.var 0))

theorem loop_yes : Closed (Eqv loopE) (.atom 1) := by
  have e : Eqv loopE (.atom 0) (.arr (.atom 0) (.atom 1)) := .given (by simp [loopE])
  have x : Der (Eqv loopE) [.atom 0] (.var 0) (.atom 0) := .var rfl
  have d : Der (Eqv loopE) [] delta (.arr (.atom 0) (.atom 1)) :=
    .lam (.app (.conv x e) x)
  have h := Der.app d (.conv d (.symm e))
  exact ⟨_,wellScoped h,h⟩

def Holds : Ty → Prop
  | .atom _ => False
  | .arr A B => Holds A → Holds B
  | .meet A B => Holds A ∧ Holds B

theorem valid {Γ m A} (d : Der Eq Γ m A) (t : ∀ B ∈ Γ, Holds B) : Holds A := by
  induction d with
  | var h => exact t _ (List.mem_of_getElem? h)
  | lam _ ih =>
    intro a
    apply ih
    intro B h
    cases List.mem_cons.mp h with
    | inl e => cases e; exact a
    | inr e => exact t _ e
  | app _ _ f x => exact f t (x t)
  | both _ _ f g => exact ⟨f t,g t⟩
  | left _ h => exact (h t).1
  | right _ h => exact (h t).2
  | conv _ e h => cases e; exact h t

theorem atom_no (i : Nat) : ¬ Closed Eq (.atom i) := by
  rintro ⟨m,_,d⟩
  exact valid d (by intro B h; cases h)

theorem loop_no : ¬ Closed (Eqv loopE) (.atom 2) :=
  fun h => atom_no 0 ((reduction loopE (.atom 0)).mpr h)

end FrontierResearch.Recursive.Reduction
