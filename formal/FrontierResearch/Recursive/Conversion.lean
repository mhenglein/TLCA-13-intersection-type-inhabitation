import FrontierResearch.Recursive.Model

namespace FrontierResearch.Recursive.Conversion
open Syntax Machine Model

variable {b : Nat} {A B C D : Ty} {E : Equations}

private theorem congrArg₂ (f : Ty → Ty → Ty) (e : A = C) (d : B = D) : f A B = f C D := by
  cases e; cases d; rfl

theorem apart (o : Old b A) (p : Clean b A) : False := by
  induction A with
  | atom i => exact Nat.not_le_of_lt o p
  | meet _ _ h _ | arr _ _ h _ => exact h o.1 p.1

theorem old_any (o : Old b A) (Γ : Ctx) (c : Code) : Real b Γ c A := by
  induction A generalizing Γ c with
  | atom i => exact fun p => False.elim (Nat.not_le_of_lt o p)
  | meet _ _ ha hb => exact ⟨ha o.1 _ _,hb o.2 _ _⟩
  | arr _ _ _ hb =>
    exact ⟨fun p => False.elim (apart o p),fun _ _ _ _ => hb o.2 _ _⟩

/-- The first clause protects the type annotation on the readback test. -/
structure Same (b : Nat) (A B : Ty) : Prop where
  rigid : Clean b A → A = B
  reverse : Clean b B → B = A
  logic : ∀ Γ c, Real b Γ c A ↔ Real b Γ c B

theorem arrow (h : Same b A C) (k : Same b B D) :
    Same b (.arr A B) (.arr C D) := by
  refine ⟨fun p => congrArg₂ Ty.arr (h.rigid p.1) (k.rigid p.2),
          fun p => congrArg₂ Ty.arr (h.reverse p.1) (k.reverse p.2), ?_⟩
  intro Γ c
  constructor
  · intro v
    constructor
    · intro p
      have e := h.reverse p.1
      have f := k.reverse p.2
      cases e; cases f
      exact v.1 p
    · exact fun Δ e x t => (k.logic _ _).mp (v.2 Δ e x ((h.logic _ _).mpr t))
  · intro v
    constructor
    · intro p
      have e := h.rigid p.1
      have f := k.rigid p.2
      cases e; cases f
      exact v.1 p
    · exact fun Δ e x t => (k.logic _ _).mpr (v.2 Δ e x ((h.logic _ _).mp t))

theorem compatible (bound : Bounded b E) (e : Eqv E A B) : Same b A B := by
  induction e with
  | given g =>
    obtain ⟨a,d⟩ := bound _ _ g
    exact ⟨fun p => False.elim (apart a p), fun p => False.elim (apart d p),
           fun Γ c => ⟨fun _ => old_any d Γ c, fun _ => old_any a Γ c⟩⟩
  | refl => exact ⟨fun _ => rfl,fun _ => rfl,fun _ _ => Iff.rfl⟩
  | symm _ h => exact ⟨h.reverse,h.rigid,fun Γ c => (h.logic Γ c).symm⟩
  | trans _ _ h k =>
    refine ⟨?_,?_,fun Γ c => (h.logic Γ c).trans (k.logic Γ c)⟩
    · intro p
      cases h.rigid p
      exact k.rigid p
    · intro p
      cases k.reverse p
      exact h.reverse p
  | arr _ _ h k => exact arrow h k
  | meet _ _ h k =>
    exact ⟨fun p => congrArg₂ Ty.meet (h.rigid p.1) (k.rigid p.2),
           fun p => congrArg₂ Ty.meet (h.reverse p.1) (k.reverse p.2),
           fun Γ c => and_congr (h.logic Γ c) (k.logic Γ c)⟩

def Fits (b : Nat) (Δ : Ctx) (ρ : Env) (Γ : Ctx) :=
  ∀ i A, Γ[i]? = some A → Real b Δ (ρ i) A

theorem fundamental {R : Ty → Ty → Prop} (ok : ∀ A B, R A B → Same b A B)
    {Γ m} (d : Der R Γ m A) {Δ ρ} (env : Fits b Δ ρ Γ) :
    Real b Δ (pack ρ m) A := by
  induction d generalizing Δ ρ with
  | var h => exact env _ _ h
  | app _ _ f x => exact (f env).2 Δ (here Δ) _ (x env)
  | both _ _ f g => exact ⟨f env,g env⟩
  | left _ f => exact (f env).1
  | right _ f => exact (f env).2
  | conv _ h f => exact ((ok _ _ h).logic _ _).mp (f env)
  | lam _ ih =>
    refine ⟨fun _ => .inl .done, ?_⟩
    intro Θ e x t
    apply back .beta
    apply ih
    intro i B h
    cases i with
    | zero =>
      have g := Option.some.inj h
      cases g
      exact t
    | succ j => exact weaken e (env j B h)

theorem recover {R : Ty → Ty → Prop} (ok : ∀ A B, R A B → Same b A B)
    (clean : Clean b A) (h : Closed R A) : Closed Eq A := by
  obtain ⟨m,_,d⟩ := h
  have env : Fits b [] Code.free [] := by
    intro i B e
    simp at e
  obtain ⟨n,_,f⟩ := (reflect_reify clean [] _).2 (fundamental ok d env)
  exact ⟨n,wellScoped f,f⟩

theorem includeD {R : Ty → Ty → Prop} {Γ m} (h : Der Eq Γ m A) : Der R Γ m A := by
  induction h with
  | var e => exact .var e
  | app _ _ f x => exact .app f x
  | lam _ f => exact .lam f
  | both _ _ f g => exact .both f g
  | left _ f => exact .left f
  | right _ f => exact .right f
  | conv _ e f => cases e; exact f

theorem conservative (bound : Bounded b E) (clean : Clean b A) :
    Closed (Eqv E) A ↔ Closed Eq A := by
  refine ⟨recover (fun _ _ => compatible bound) clean, ?_⟩
  rintro ⟨m,s,d⟩
  exact ⟨m,s,includeD d⟩

end FrontierResearch.Recursive.Conversion
