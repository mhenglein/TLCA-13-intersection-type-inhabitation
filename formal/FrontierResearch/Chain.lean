import FrontierResearch.Recursive.Syntax

namespace FrontierResearch.Chain
open Rules (Tm Scoped Inhab Has Sub ident)
open Recursive.Syntax

inductive World | root | l | r
open World

def Reach (w v : World) := w = root ∨ w = v

theorem refl (u : World) : Reach u u := .inr rfl

theorem trans {u v w} (h : Reach u v) (g : Reach v w) : Reach u w := by
  rcases h with h|h
  · exact .inl h
  · cases h; exact g

def Holds : Ty → World → Prop
  | .atom 0 => fun w => w = l
  | .atom 1 => fun w => w = r
  | .atom (_+2) => fun w => w ≠ root
  | .meet a b => fun w => Holds a w ∧ Holds b w
  | .arr a b => fun w => ∀ v, Reach w v → Holds a v → Holds b v

theorem persist {w v} (e : Reach w v) (A : Ty) : Holds A w → Holds A v := by
  induction A with
  | atom i =>
    rcases e with e|e
    · subst w
      match i with
      | 0 | 1 | _+2 => simp [Holds]
    · cases e; exact id
  | meet _ _ f g => exact fun h => ⟨f h.1,g h.2⟩
  | arr a b => exact fun h t d => h t (trans e d)

theorem sound {Γ m A} (h : Der Eq Γ m A) (w : World)
    (u : ∀ (i : Nat) a, Γ[i]? = some a → Holds a w) : Holds A w := by
  induction h generalizing w with
  | var e => exact u _ _ e
  | lam _ f =>
    intro v e x
    apply f
    intro i a d
    cases i with
    | zero => cases Option.some.inj d; exact x
    | succ i => exact persist e _ (u i _ d)
  | app _ _ f g => exact f w u w (refl w) (g w u)
  | both _ _ f g => exact ⟨f w u,g w u⟩
  | left _ f => exact (f w u).1
  | right _ f => exact (f w u).2
  | conv _ d f => cases d; exact f w u

def source : Ty :=
  .arr (.meet (.arr (.arr (.atom 0) (.atom 1)) (.atom 2))
              (.arr (.arr (.atom 1) (.atom 0)) (.atom 2))) (.atom 2)

theorem negative : ¬ Closed Eq source := by
  rintro ⟨_,_,d⟩
  have g := sound d root (by intro i a e; simp at e)
  apply g root (refl _) _ rfl
  constructor
  · intro v _ h e
    subst v
    cases (show l = r from h l (.inl rfl) rfl)
  · intro v _ h e
    subst v
    cases (show r = l from h r (.inl rfl) rfl)

open Rules.Sys Rules.Ty
variable {s : Rules.Sys}

def instanceTy (a b c : Rules.Ty s) :=
  arr (meet (arr (arr a b) c) (arr (arr b a) c)) c

def term : Tm := .lam (.app (.var 0) ident)

theorem ordered (a b c : Rules.Ty s) (d : Sub a b ∨ Sub b a) :
    Has [] term (instanceTy a b c) := by
  apply Has.lam
  rcases d with d|d
  · exact .app (.sub (.var rfl) .left) (.lam (.sub (.var rfl) d))
  · exact .app (.sub (.var rfl) .right) (.lam (.sub (.var rfl) d))

def bit (p : s ≠ Sc) (b : Bool) : Rules.Ty s := if b then phi p else w

theorem uniform (p : s ≠ Sc) (a b c : Bool) :
    Has [] term (instanceTy (bit p a) (bit p b) (bit p c)) := by
  apply ordered
  cases a <;> cases b
  · exact .inl .refl
  · exact .inl (.wPhi p)
  · exact .inr (.wPhi p)
  · exact .inl .refl

def allBits (p : s ≠ Sc) := fun a b c => instanceTy (bit p a) (bit p b) (bit p c)
def both (f : Bool → Rules.Ty s) := meet (f false) (f true)
def eight (p : s ≠ Sc) := both fun a => both fun b => both (allBits p a b)

theorem combine {f : Bool → Rules.Ty s} (h : ∀ b, Has [] term (f b)) : Has [] term (both f) :=
  .both (h false) (h true)

theorem positive (p : s ≠ Sc) : Inhab (eight p) :=
  ⟨term,⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩,
   combine (fun a => combine (fun b => combine (uniform p a b)))⟩

end FrontierResearch.Chain
