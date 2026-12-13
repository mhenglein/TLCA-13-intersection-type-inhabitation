import FrontierResearch.Conserve.Fixed

namespace FrontierResearch.Conserve
open Rules Sys Ty Recursive.Machine Transfer

def Real : Ty CDZ → Pred
  | w => W
  | phi _ => F
  | top _ => fun _ _ => True
  | meet a b => fun Γ c => Real a Γ c ∧ Real b Γ c
  | arr a b => Fn (Real a) (Real b)

variable {Γ Δ : Ctx} {c d : Code} {A B : Ty CDZ}

theorem more (e : Ext Γ Δ) (h : Real A Γ c) : Real A Δ c := by
  induction A with
  | w => exact wc.more e h
  | phi => exact fc.more e h
  | top => exact True.intro
  | meet _ _ f g => exact ⟨f h.1,g h.2⟩
  | arr => exact fun Θ u => h Θ (later e u)

theorem back (s : Step c d) (h : Real A Γ d) : Real A Γ c := by
  induction A generalizing Γ c d with
  | w => exact wc.back s h
  | phi => exact fc.back s h
  | top => exact True.intro
  | meet _ _ f g => exact ⟨f s h.1,g s h.2⟩
  | arr _ _ _ g => exact fun Δ e x v => g (.op s) (h Δ e x v)

theorem order (h : Sub A B) : Below (Real A) (Real B) := by
  induction h with
  | refl => exact fun t => t
  | trans _ _ i j => exact fun t => j (i t)
  | left => exact fun t => t.1
  | right => exact fun t => t.2
  | pair _ _ i j => exact fun t => ⟨i t,j t⟩
  | variance _ _ i j => exact fun t Δ e x v => j (t Δ e x (i v))
  | dist => exact fun t Δ e x v => ⟨t.1 Δ e x v,t.2 Δ e x v⟩
  | greatest _ => exact fun _ => True.intro
  | etaTop _ => exact fun _ _ _ _ _ => True.intro
  | wPhi _ => exact included
  | phiIn _ => exact fun h => ⟨_,_,image,h⟩
  | phiOut _ => exact pre.up
  | hlIn _ _ => exact pre.down
  | hlOut _ _ => exact fun h => h _ _ image
  | scIn _ e | scOut _ e => rcases e with e | e <;> cases e
  | iIn _ e | iOut _ e => cases e

def EnvOk (Γ : Ctx) (Λ : List (Ty CDZ)) (ρ : Env) :=
  ∀ i a, Λ[i]? = some a → Real a Γ (ρ i)

theorem fundamental {Λ m ρ} (t : Has Λ m A) (h : EnvOk Γ Λ ρ) :
    Real A Γ (pack ρ m) := by
  induction t generalizing Γ ρ with
  | var v => exact h _ _ v
  | both _ _ f g => exact ⟨f h,g h⟩
  | sub _ s f => exact order s (f h)
  | any _ => exact True.intro
  | app _ _ f g => exact f h _ (here _) _ (g h)
  | lam _ f =>
    intro Δ e x v
    apply back .beta
    apply f
    intro i a b
    cases i with
    | zero =>
      cases Option.some.inj b
      exact v
    | succ i => exact more e (h i a b)

theorem old (A : H) : Candidate A (Real (keep A)) := by
  induction A with
  | w => exact wc
  | phi => exact fc
  | top u => exact False.elim u
  | meet _ _ f g => exact inter f g
  | arr _ _ f g => exact arrow f g

theorem hl_scoped {m A} (t : Has Γ m A) : Scoped Γ.length m := by
  induction t with
  | var e => obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp e; exact h
  | both _ _ f _ | sub _ _ f | lam _ f => exact f
  | app _ _ f g => exact ⟨f,g⟩
  | any u => exact False.elim u

/-- Interpret at one inhabited dummy level so even unused closure entries
    are safe. Abstract it from the readback and apply to identity. -/
theorem fromCDZ {A : H} {m} (t : Has [] m (keep A)) : Inhab A := by
  let ρ : Env := fun _ => .free 0
  have ok : EnvOk [P] [] ρ := by intro i a v; simp at v
  have y := fundamental t ok
  have s : Safe [P].length (pack ρ m) := safePack (fun _ => .free (by simp)) m
  obtain ⟨n,_,v⟩ := (old A).read y _ (here _) s
  have p : Has [] ident P := .sub (.lam (.sub (.var rfl) (.wPhi _))) (.phiIn _)
  have w := Has.app (Has.lam v) p
  exact ⟨_,hl_scoped w,w⟩

theorem equivalence (A : H) : Inhab (keep A) ↔ Inhab A := by
  refine ⟨?_,toCDZ.closed⟩
  rintro ⟨m,_,d⟩
  exact fromCDZ d

/-- A top-typed free occurrence is permitted on the CDZ side. -/
theorem open_control :
    Has [] (.app (.lam ident) (.var 0)) (keep (arr w w)) ∧
    ¬ Has [] (.app (.lam ident) (.var 0)) (arr (s := HL) w w) := by
  constructor
  · exact .app (.lam (identity _ _)) (.any (show Universal CDZ from trivial))
  · intro h
    exact (Nat.lt_irrefl 0) (hl_scoped h).2

end FrontierResearch.Conserve
