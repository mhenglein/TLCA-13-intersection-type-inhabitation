import FrontierResearch.Boolean.Test

namespace FrontierResearch.Boolean
open Rules Ty Sys

/-- Retain only the last rule that builds the syntax of the common subject. -/
def Core (Γ : List S) : Tm → S → Prop
  | .var i, A => Γ[i]? = some A
  | .app f x, A => ∃ B, Has Γ f (arr B A) ∧ Has Γ x B
  | .lam m, A => ∃ B C, A = arr B C ∧ Has (B :: Γ) m C

theorem expose {Γ m A} (d : Has (s := Sc) Γ m A) {p} (h : p ∈ paths A) :
    ∃ B, Core Γ m B ∧ ∃ q ∈ paths B, ∀ k, Sub (slot p k) (slot q k) := by
  induction d generalizing p with
  | var v => exact ⟨_,v,_,h,fun _ => .refl⟩
  | app f x _ _ => exact ⟨_,⟨_,f,x⟩,_,h,fun _ => .refl⟩
  | lam d _ => exact ⟨_,⟨_,_,rfl,d⟩,_,h,fun _ => .refl⟩
  | both _ _ i j => exact (List.mem_append.mp h).elim i j
  | any _ => simp [paths] at h
  | sub _ u i =>
    obtain ⟨q,k,f⟩ := project u h
    obtain ⟨B,c,r,y,g⟩ := i k
    exact ⟨B,c,r,y,fun n => .trans (f n) (g n)⟩

namespace Tower
variable {L : Tower} {i : Nat} {A B : L.Col i}

theorem apply_good (f : L.Good (i := i) (fun r => arr (A r) (B r))) (a : L.Good A) :
    L.Good B := by
  apply spec.mpr
  intro j e p h all
  apply spec.mp f j e (fun r => A (L.back e r) :: p r)
    (fun r => List.mem_map.mpr ⟨_,h r,rfl⟩)
  intro k
  cases k with
  | zero => exact pull e a
  | succ k => exact all k

theorem abstract_good (f : ∀ j (h : i ≤ j),
    L.Good (i := j) (fun r => A (L.back h r)) →
    L.Good (i := j) (fun r => B (L.back h r))) :
    L.Good (i := i) (fun r => arr (A r) (B r)) := by
  apply spec.mpr
  intro j e p hp all
  obtain ⟨q,H⟩ := Classical.axiomOfChoice (fun r => List.mem_map.mp
    (show p r ∈ (paths (B (L.back e r))).map (A (L.back e r) :: ·) from hp r))
  have eq : p = fun r => A (L.back e r) :: q r := funext (fun r => (H r).2.symm)
  rw [eq] at all
  have g := f j e (all 0)
  apply spec.mp g j (Nat.le_refl _) q
  · intro r; rw [L.same]; exact (H r).1
  · exact fun k => all (k+1)

def Fits (L : Tower) {i : Nat} (Γ : L.Row i → List S) :=
  ∀ k, L.Good (i := i) (fun r => slot (Γ r) k)

theorem reindex {Γ : L.Row i → List S} (f : L.Fits Γ) {j} (h : i ≤ j) :
    L.Fits (i := j) (fun r => Γ (L.back h r)) :=
  fun k => pull h (f k)

theorem sound {m : Tm} {Γ : L.Row i → List S}
    (d : ∀ r, Has (Γ r) m (A r)) (f : L.Fits Γ) : L.Good A := by
  induction m generalizing i
  all_goals
    apply spec.mpr
    intro j e p hp all
    obtain ⟨C,H⟩ := Classical.axiomOfChoice (fun r => expose (d _) (hp r))
    have valid := reindex f e
    suffices test : L.Good (i := j) C by
      obtain ⟨q,E⟩ := Classical.axiomOfChoice (fun r => (H r).2)
      apply spec.mp test j (Nat.le_refl _) q
      · intro r; rw [L.same]; exact (E r).1
      · exact fun k => monotone (fun r => (E r).2 k) (all k)
  case var k =>
    have eq : C = fun r => slot (Γ (L.back e r)) k := by
      funext r
      have t : (Γ (L.back e r))[k]? = some (C r) := (H r).1
      simp [slot,t]
    rw [eq]; exact valid k
  case app u v a b =>
    obtain ⟨D,K⟩ := Classical.axiomOfChoice (fun r =>
      show ∃ X, Has (Γ (L.back e r)) u (arr X (C r)) ∧ Has (Γ (L.back e r)) v X
      from (H r).1)
    exact apply_good (A := D) (a (fun r => (K r).1) valid) (b (fun r => (K r).2) valid)
  case lam u a =>
    obtain ⟨D,K⟩ := Classical.axiomOfChoice (fun r =>
      show ∃ X Y, C r = arr X Y ∧ Has (X :: Γ (L.back e r)) u Y from (H r).1)
    obtain ⟨E,F⟩ := Classical.axiomOfChoice K
    rw [show C = fun r => arr (D r) (E r) from funext (fun r => (F r).1)]
    apply abstract_good
    intro n h t
    apply a (Γ := fun r => D (L.back h r) :: Γ (L.back e (L.back h r)))
      (fun r => (F _).2)
    intro k
    cases k with
    | zero => exact t
    | succ k => exact reindex valid h k

theorem necessary {A : S} (d : Inhab A) (L : Tower) :
    L.Good (i := 0) (fun _ => A) := by
  obtain ⟨m,_,h⟩ := d
  apply sound (m := m) (Γ := fun _ => []) (fun _ => h)
  intro k
  simp only [empty_slot]
  exact top_good ..

end Tower

end FrontierResearch.Boolean
