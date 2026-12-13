import FrontierResearch.Conserve.Drop

namespace FrontierResearch.Conserve
open Rules Sys Ty Recursive.Machine

variable {Γ Δ Θ : Ctx} {A B : H} {c d : Code} {m : Tm}

def Ext (Γ Δ : Ctx) : Prop := ∃ p : Ctx, Δ = p ++ Γ
theorem here (Γ : Ctx) : Ext Γ Γ := ⟨[],rfl⟩

theorem later (h : Ext Γ Δ) (g : Ext Δ Θ) : Ext Γ Θ := by
  obtain ⟨p,rfl⟩ := h
  obtain ⟨q,rfl⟩ := g
  exact ⟨q ++ p, (List.append_assoc _ _ _).symm⟩

def Typed (Γ : Ctx) (c : Code) (A : H) :=
  ∃ m, Read Γ.length c m ∧ Has Γ m A

/-- The scope guard leaves the semantic carrier unrestricted, including at Ω. -/
def Stable (A : H) (Γ : Ctx) (c : Code) :=
  ∀ Δ, Ext Γ Δ → Safe Δ.length c → Typed Δ c A

theorem fresh (A : H) (Γ : Ctx) : Stable A (A :: Γ) (.free Γ.length) := by
  rintro _ ⟨p,rfl⟩ _
  refine ⟨.var p.length, ?_, .var ?_⟩
  · have e : (p ++ A :: Γ).length - (Γ.length+1) = p.length := by simp
    exact e ▸ (Read.free (k := (p ++ A :: Γ).length) (i := Γ.length)
      (by rw [List.length_append,List.length_cons]; omega))
  · simp

theorem freshSub (h : Has (A :: Γ) (.var 0) B) : Sub A B := by
  generalize e : Tm.var 0 = m at h
  generalize g0 : A :: Γ = Θ at h
  induction h with
  | var v =>
    cases e; cases g0
    cases Option.some.inj (show some A = _ from v)
    exact .refl
  | sub _ u f => exact .trans (f e g0) u
  | both _ _ f g => exact .pair (f e g0) (g e g0)
  | app | lam => cases e
  | any u => exact False.elim u

theorem invertApp (h : Has (A :: Γ) (.app m (.var 0)) B) :
    Has (A :: Γ) m (arr A B) := by
  generalize e : Tm.app m (.var 0) = n at h
  generalize g0 : A :: Γ = Θ at h
  induction h with
  | app f x _ _ => cases e; cases g0; exact .sub f (.variance (freshSub x) .refl)
  | sub _ u f => exact .sub (f e g0) (.variance .refl u)
  | both _ _ f g => exact .sub (.both (f e g0) (g e g0)) .dist
  | var | lam => cases e
  | any u => exact False.elim u

/-- Test on a new level. In the neutral case remove that level from the function. -/
theorem readArrow (h : Typed (A :: Γ) (.app c (.free Γ.length)) B)
    (safe : Safe Γ.length c) : Typed Γ c (arr A B) := by
  obtain ⟨t,r,u⟩ := h
  generalize e : Code.app c (.free Γ.length) = d at r
  generalize l : (A :: Γ).length = k at r
  induction r generalizing c with
  | free | lam => cases e
  | app _ f x _ _ =>
    cases e; cases l
    have a : Read (A :: Γ).length (.free Γ.length) (.var 0) := by
      simpa using (Read.free (k := Γ.length+1) (i := Γ.length) (by omega))
    cases deterministic a x
    obtain ⟨m,h,g⟩ := lowerRead (l := 0) f safe.drop rfl
    exact ⟨m,h,lowerHas (Δ := []) (invertApp u) g rfl⟩
  | step s r ih =>
    cases e; cases l
    cases s with
    | beta => exact ⟨_,.lam r,.lam u⟩
    | op v =>
      obtain ⟨m,t,y⟩ := ih (Safe.step v safe) u rfl rfl
      exact ⟨m,.step v t,y⟩

abbrev Pred := Ctx → Code → Prop

def Fn (X Y : Pred) : Pred :=
  fun Γ c => ∀ Δ, Ext Γ Δ → ∀ x, X Δ x → Y Δ (.app c x)

structure Candidate (A : H) (X : Pred) : Prop where
  more : ∀ {Γ Δ c}, Ext Γ Δ → X Γ c → X Δ c
  back : ∀ {Γ c d}, Step c d → X Γ d → X Γ c
  reflect : ∀ {Γ c}, Neu c → Stable A Γ c → X Γ c
  read : ∀ {Γ c}, X Γ c → Stable A Γ c

variable {X Y : Pred}

theorem maximum (A : H) : Candidate A (Stable A) where
  more e h Θ f := h Θ (later e f)
  back s h Δ e safe := by
    obtain ⟨m,r,t⟩ := h Δ e (Safe.step s safe)
    exact ⟨m,.step s r,t⟩
  reflect _ h := h
  read h := h

theorem changeTy (x : Candidate A X) (ab : Sub A B) (ba : Sub B A) :
    Candidate B X where
  more := x.more
  back := x.back
  reflect n t := by
    apply x.reflect n
    intro Δ e s
    obtain ⟨m,r,h⟩ := t Δ e s
    exact ⟨m,r,.sub h ba⟩
  read v Δ e s := by
    obtain ⟨m,r,h⟩ := x.read v Δ e s
    exact ⟨m,r,.sub h ab⟩

theorem inter (x : Candidate A X) (y : Candidate B Y) :
    Candidate (meet A B) (fun Γ c => X Γ c ∧ Y Γ c) where
  more e h := ⟨x.more e h.1,y.more e h.2⟩
  back s h := ⟨x.back s h.1,y.back s h.2⟩
  reflect n t := by
    constructor
    · apply x.reflect n
      intro Δ e s
      obtain ⟨m,r,h⟩ := t Δ e s
      exact ⟨m,r,.sub h .left⟩
    · apply y.reflect n
      intro Δ e s
      obtain ⟨m,r,h⟩ := t Δ e s
      exact ⟨m,r,.sub h .right⟩
  read v Δ e s := by
    obtain ⟨m,r,h⟩ := x.read v.1 Δ e s
    obtain ⟨n,q,g⟩ := y.read v.2 Δ e s
    cases deterministic r q
    exact ⟨m,r,.both h g⟩

theorem arrow (x : Candidate A X) (y : Candidate B Y) : Candidate (arr A B) (Fn X Y) where
  more e h Θ f := h Θ (later e f)
  back s h Δ e d v := y.back (.op s) (h Δ e d v)
  reflect n t Δ e d v := by
    apply y.reflect (.app n)
    intro Θ f safe
    cases safe with
    | app a b =>
      obtain ⟨m,r,h⟩ := t Θ (later e f) a
      obtain ⟨k,q,g⟩ := x.read v Θ f b
      exact ⟨_,.app n r q,.app h g⟩
  read v Δ e safe := by
    have z := x.reflect .free (fresh A Δ)
    have b := v (A :: Δ) (later e ⟨[A],rfl⟩) _ z
    apply readArrow _ safe
    exact y.read b _ (here _) (.app (safe.more (by simp)) (.free (by simp)))

end FrontierResearch.Conserve
