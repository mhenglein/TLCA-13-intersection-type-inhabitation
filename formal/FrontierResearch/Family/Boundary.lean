import FrontierResearch.Family.Reduction

/-! Limits of agreement on the translated inputs. -/
namespace FrontierResearch.Family
open Rules Ty Sys

variable {s : Sys} (z : Kit s)

/-- The example in Part III has a full inhabitant but no bare one.
    Collapse φ to ω in a bare derivation and use the ordinary truth test. -/
theorem Controls.worked_not_plain : ¬ Plain (target z Controls.testBoth) := by
  rintro ⟨m,_,d⟩
  have t := (d.replace (w : Ty HL) w).has
  have bad := Control.sound hl.h t (by intro _ h; cases h)
  exact bad ⟨fun h => h.elim,fun h => h.elim⟩

namespace Boundary

/-- An existential test for a pair of simultaneous conditions. -/
def existsBoth (A B : Form) := (Form.gate true A B).neg

def f : Form := .test (.var 0)

def last : Form :=
  .gate true f (.neg (.test (.cap (.var 1) (.cup (.var 2) (.var 0)))))

/-- ∃x (¬F(x) ∧ ∃y (¬F(y) ∧ ∀t ¬(F(t) ∧ ¬F(y ∩ (x ∪ t))))). -/
def exampleForm := existsBoth f.neg (existsBoth f.neg last)

def twice (t : Tm) := Tm.app (.app (.var 0) (.lam (.lam t))) (.lam (.lam t))

theorem use_both (A B : Form) (ρ : Nat → Bool) {Γ t}
    (h : ∀ bit, Has (B.ty z (env true ρ bit) :: A.ty z (env true ρ bit) ::
      (existsBoth A B).ty z ρ :: Γ) t w) :
    Has ((existsBoth A B).ty z ρ :: Γ) (twice t) w := by
  have d : Has ((existsBoth A B).ty z ρ :: Γ) (.lam (.lam t)) ((Form.gate true A B).ty z ρ) :=
    .both (.lam (.lam (h true))) (.lam (.lam (h false)))
  exact .app (.app (.sub (Has.var (i := 0) rfl) .left) d) d

def term := Tm.lam (twice (twice (.app (.app (.var 0) (.var 3)) (.var 1))))

/-- The term uses the t = ¬x branch. Then y ∩ (x ∪ t) evaluates to y. -/
theorem folds (e : s = HL ∨ s = CDZ) : Has [] term (target z exampleForm) := by
  have low := fold_low z e
  have high := fold_high z
  apply Has.lam
  apply use_both z f.neg (existsBoth f.neg last) (fun _ => false)
  intro x
  apply use_both z f.neg last _
  intro y
  cases x
  · cases y <;> exact .app (.app (.sub (.var rfl) .left) (.sub (.sub (.var rfl) .left) low)) (.var rfl)
  · cases y <;> exact .app (.app (.sub (.var rfl) .right) (.sub (.sub (.var rfl) .left) high)) (.var rfl)

theorem inhabited (e : s = HL ∨ s = CDZ) : Inhab (target z exampleForm) :=
  ⟨term,by simp [term,twice,Scoped],folds z e⟩

def emptyOnly : Board dhm Bool where
  ok X := ∀ i, ¬ X i
  down h t i a := t i (h i a)
  empty _ := id
  reject h := h true trivial
  flip e := by cases e

theorem test : exampleForm.holds emptyOnly.ops (fun _ _ => False) := by
  have both (A B : Form) (ρ : Nat → Bool → Prop) (x : Bool → Prop)
      (a : A.holds emptyOnly.ops (env true ρ x)) (b : B.holds emptyOnly.ops (env true ρ x)) :
      (existsBoth A B).holds emptyOnly.ops ρ :=
    Form.neg_iff.mpr (fun h => h x ⟨a,b⟩)
  apply both _ _ _ (fun i => i = true)
  · exact Form.neg_iff.mpr (fun h => h true rfl)
  apply both _ _ _ (fun i => i = false)
  · exact Form.neg_iff.mpr (fun h => h false rfl)
  intro t h
  apply (Form.neg_iff.mp h.2)
  change ∀ i : Bool, ¬ (i = false ∧ (i = true ∨ t i))
  rintro _ ⟨rfl,a|b⟩
  · cases a
  · exact h.1 false b

theorem fails : ¬ Inhab (target dhm exampleForm) := Board.refute dhm emptyOnly rfl test

theorem separation : Inhab (target hl exampleForm) ∧ Inhab (target cdz exampleForm) ∧
    ¬ Inhab (target dhm exampleForm) :=
  ⟨inhabited hl (.inl rfl),inhabited cdz (.inr rfl),fails⟩

theorem shape : ∃ c, target z exampleForm = arr c w ∧ Shape c :=
  ⟨_,rfl,image z exampleForm _⟩

/-- Even among compiled mask formulas the original self-dual games
    cannot characterize DHM typing. The HL witness rules out every
    such countermodel, independently of the system index. -/
theorem gap {I : Type} (g : Game I) (n : Nat) (h : exampleForm.depth ≤ n) :
    Check dhm g (n+1) (fun _ => target dhm exampleForm) := by
  apply arrow.mpr
  intro t
  have b := (compile_sets dhm g exampleForm (fun _ _ => false) n h).mp t
  rw [show asSets (I := I) (fun _ _ => false) = (fun _ _ => False) by
    funext x i; simp [asSets]] at b
  exact False.elim (refute hl g b separation.1)

end Boundary
end FrontierResearch.Family
