import FrontierResearch.OneAtom.Tag

namespace FrontierResearch.OneAtom
open Recursive.Syntax Recursive.Conversion Recursive.Machine Recursive.Model
open Rules (Tm)

variable {a i : Nat} {Γ Δ : Ctx} {A B : Ty} {m n : Tm}

def Reflect (a : Nat) (m : Tm) :=
  ∀ {Γ A}, Der Eq (Γ.map (encode a)) m (encode a A) → Der Eq Γ m A

def Track (a : Nat) (m : Tm) :=
  ∀ {Γ T}, Der Eq (Γ.map (encode a)) m T → Origin a Γ m T

theorem variable_track (a i : Nat) : Track a (.var i) := by
  intro Γ T t
  generalize u : Γ.map (encode a) = Δ at t
  generalize e : Tm.var i = m at t
  induction t with
  | var h =>
    cases e; cases u
    rw [List.getElem?_map] at h
    cases v : Γ[i]? with
    | none => simp [v] at h
    | some x =>
      rw [v] at h
      cases Option.some.inj h
      exact origin a (.var v)
  | both _ _ f g => exact ⟨f u e,g u e⟩
  | left _ f => exact (f u e).1
  | right _ f => exact (f u e).2
  | conv _ q f => cases q; exact f u e
  | lam | app => cases e

theorem app_track (f : Track a m) (g : Reflect a n) : Track a (.app m n) := by
  intro Γ T t
  generalize u : Γ.map (encode a) = Δ at t
  generalize e : Tm.app m n = r at t
  induction t with
  | app op x _ _ =>
    cases e; cases u
    rcases f op with ⟨_,_,rfl,_⟩|⟨A,B,rfl,rfl,d⟩
    · exact True.intro
    · exact origin a (.app d (g x))
  | both _ _ h k => exact ⟨h u e,k u e⟩
  | left _ h => exact (h u e).1
  | right _ h => exact (h u e).2
  | conv _ q h => cases q; exact h u e
  | lam | var => cases e

def Lambdas (Γ : Ctx) (n : Tm) : Ty → Prop
  | .atom _ => False
  | .meet A B => Lambdas Γ n A ∧ Lambdas Γ n B
  | .arr X Y => Der Eq (X :: Γ) n Y

theorem invert (h : Der Eq Γ (.lam m) A) : Lambdas Γ m A := by
  generalize e : Tm.lam m = t at h
  induction h with
  | lam d _ => cases e; exact d
  | both _ _ f g => exact ⟨f e,g e⟩
  | left _ f => exact (f e).1
  | right _ f => exact (f e).2
  | conv _ u f => cases u; exact f e
  | var | app => cases e

theorem lam_reflect (h : Reflect a m) : Reflect a (.lam m) := by
  intro Γ A t
  induction A with
  | atom => exact False.elim (invert t).1
  | arr X Y => exact .lam (h (Γ := X :: Γ) (invert t))
  | meet _ _ f g => exact .both (f (.left t)) (g (.right t))

/-- Induct on the finite readback, never on a guessed bound on inhabitants. -/
theorem reflect_read (a : Nat) {k c} (r : Read k c m) :
    Reflect a m ∧ (Neu c → Track a m) := by
  induction r with
  | free =>
    exact ⟨fun h => decode (variable_track _ _ h),fun _ => variable_track _ _⟩
  | app v _ _ f g =>
    have t : Track a _ := app_track (f.2 v) g.1
    exact ⟨fun h => decode (t h),fun _ => t⟩
  | lam _ h => exact ⟨lam_reflect h.1,fun v => by cases v⟩
  | step s _ h => exact ⟨h.1,fun v => False.elim (stuck v s)⟩

theorem recover_code {R : Ty → Ty → Prop}
    (ok : ∀ A B, R A B → Same a A B) (h : Closed R (encode a A)) :
    Closed Eq A := by
  obtain ⟨m,_,d⟩ := h
  have env : Fits a [] Code.free [] := by intro i B e; simp at e
  have clean : Clean a (encode a A) := by
    have aux : ∀ t : Ty, All (fun j => j = a) t → Clean a t := by
      intro t
      induction t with
      | atom i => exact fun e => Nat.le_of_eq (Eq.symm e)
      | arr _ _ f g | meet _ _ f g => exact fun h => ⟨f h.1,g h.2⟩
    exact aux _ (only a A)
  obtain ⟨n,r,u⟩ := (reflect_reify clean [] _).2 (fundamental ok d env)
  have t : Der Eq [] n A := (reflect_read a r).1 (Γ := []) u
  exact ⟨n,wellScoped t,t⟩

theorem reduction {R : Ty → Ty → Prop} (ok : ∀ A B, R A B → Same a A B) (A : Ty) :
    Closed Eq A ↔ Closed R (encode a A) := by
  refine ⟨?_,recover_code ok⟩
  rintro ⟨m,h,d⟩
  exact ⟨m,h,includeD (forward a d)⟩

theorem ordinary (a : Nat) (A : Ty) : Closed Eq A ↔ Closed Eq (encode a A) :=
  reduction (by
    intro X Y e
    cases e
    exact ⟨fun _ => rfl,fun _ => rfl,fun _ _ => Iff.rfl⟩) A

theorem ground {E} (b : Bounded a E) (A : Ty) : Closed Eq A ↔ Closed (Eqv E) (encode a A) :=
  reduction (fun _ _ => compatible b) A

theorem trees (d : Regular.Table a) (A : Ty) :
    Closed Eq A ↔ Closed (Regular.TreeEq d) (encode a A) :=
  reduction (fun _ _ => Regular.compatible_tree) A

end FrontierResearch.OneAtom
