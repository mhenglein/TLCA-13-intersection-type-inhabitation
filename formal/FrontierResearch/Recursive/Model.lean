import FrontierResearch.Recursive.Machine

namespace FrontierResearch.Recursive.Model
open Syntax Machine

def Ext (Γ Δ : Ctx) : Prop := ∃ p : Ctx, Δ = p ++ Γ

theorem here (Γ : Ctx) : Ext Γ Γ := ⟨[],rfl⟩

theorem later {Γ Δ Θ} (e : Ext Γ Δ) (d : Ext Δ Θ) : Ext Γ Θ := by
  obtain ⟨p,rfl⟩ := e
  obtain ⟨q,rfl⟩ := d
  exact ⟨q ++ p, (List.append_assoc _ _ _).symm⟩

def Typed (Γ : Ctx) (c : Code) (A : Ty) : Prop :=
  ∃ m, Read Γ.length c m ∧ Der Eq Γ m A

def Stable (Γ : Ctx) (c : Code) (A : Ty) : Prop := ∀ Δ, Ext Γ Δ → Typed Δ c A

/-- A clean function must either reach a closure or already admit typed readback.
    Only the former case will need a fresh test argument. -/
def Real (b : Nat) (Γ : Ctx) (c : Code) : Ty → Prop
  | .atom i => b ≤ i → Stable Γ c (.atom i)
  | .meet A B => Real b Γ c A ∧ Real b Γ c B
  | .arr A B =>
    (Clean b (.arr A B) → ReachesFunction c ∨ Stable Γ c (.arr A B)) ∧
    ∀ Δ, Ext Γ Δ → ∀ x, Real b Δ x A → Real b Δ (.app c x) B

variable {b : Nat} {Γ Δ : Ctx} {c d : Code} {A : Ty}

theorem weaken (e : Ext Γ Δ) (h : Real b Γ c A) : Real b Δ c A := by
  induction A with
  | atom i => exact fun p Θ f => h p Θ (later e f)
  | meet A B ha hb => exact ⟨ha h.1,hb h.2⟩
  | arr A B _ _ =>
    refine ⟨fun p => ?_,fun Θ f => h.2 Θ (later e f)⟩
    exact (h.1 p).imp_right (fun t Θ f => t Θ (later e f))

theorem backStable (s : Step c d) (h : Stable Γ d A) : Stable Γ c A := by
  intro Δ e
  obtain ⟨m,r,t⟩ := h Δ e
  exact ⟨m,.step s r,t⟩

theorem back (s : Step c d) (h : Real b Γ d A) : Real b Γ c A := by
  induction A generalizing c d Γ with
  | atom i => exact fun p => backStable s (h p)
  | meet A B ha hb => exact ⟨ha s h.1,hb s h.2⟩
  | arr A B _ ih =>
    exact ⟨fun p => (h.1 p).imp (.step s) (backStable s),
           fun Δ e x hx => ih (.op s) (h.2 Δ e x hx)⟩

theorem fresh (A : Ty) (Γ : Ctx) : Stable (A :: Γ) (.free Γ.length) A := by
  rintro _ ⟨p,rfl⟩
  refine ⟨.var p.length, ?_, .var ?_⟩
  · have e : (p ++ A :: Γ).length - (Γ.length+1) = p.length := by
      rw [List.length_append, List.length_cons, Nat.add_sub_cancel]
    exact e ▸ (Read.free (k := (p ++ A :: Γ).length) (i := Γ.length)
      (by rw [List.length_append,List.length_cons]; exact Nat.le_add_left _ _))
  · simp

theorem reflect_reify (clean : Clean b A) :
    ∀ (Γ : Ctx) (c : Code),
      (Neu c → Stable Γ c A → Real b Γ c A) ∧ (Real b Γ c A → Typed Γ c A) := by
  induction A with
  | atom i =>
    exact fun Γ _ => ⟨fun _ t _ => t, fun h => h clean Γ (here Γ)⟩
  | meet A B ha hb =>
    intro Γ c
    constructor
    · intro neu t
      constructor
      · apply (ha clean.1 Γ c).1 neu
        intro Δ e
        obtain ⟨m,r,d⟩ := t Δ e
        exact ⟨m,r,.left d⟩
      · apply (hb clean.2 Γ c).1 neu
        intro Δ e
        obtain ⟨m,r,d⟩ := t Δ e
        exact ⟨m,r,.right d⟩
    · intro h
      obtain ⟨m,r,d⟩ := (ha clean.1 Γ c).2 h.1
      obtain ⟨n,s,f⟩ := (hb clean.2 Γ c).2 h.2
      cases deterministic r s
      exact ⟨m,r,.both d f⟩
  | arr A B ha hb =>
    intro Γ c
    constructor
    · intro neu t
      refine ⟨fun _ => .inr t, ?_⟩
      intro Δ e x hx
      apply (hb clean.2 Δ (.app c x)).1 (.app neu)
      intro Θ f
      obtain ⟨m,r,d⟩ := t Θ (later e f)
      obtain ⟨n,s,g⟩ := (ha clean.1 Θ x).2 (weaken f hx)
      exact ⟨.app m n,.app neu r s,.app d g⟩
    · intro h
      cases h.1 clean with
      | inr t => exact t Γ (here Γ)
      | inl l =>
        have x := (ha clean.1 (A :: Γ) _).1 .free (fresh A Γ)
        have y := h.2 (A :: Γ) ⟨[A],rfl⟩ _ x
        obtain ⟨n,r,d⟩ := (hb clean.2 (A :: Γ) _).2 y
        exact ⟨.lam n,read_function l r,.lam d⟩

end FrontierResearch.Recursive.Model
