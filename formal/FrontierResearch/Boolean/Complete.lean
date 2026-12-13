import FrontierResearch.Boolean.Matrix
import FrontierResearch.Boolean.Sound

namespace FrontierResearch.Boolean
open Rules Ty Sys

open Matrix

/-- Every stage processes the entire finite menu available at its start. -/
structure Run where
  M : Nat → Matrix
  prev : ∀ i, (M (i+1)).I → (M i).I
  keep : ∀ i, (M i).Extends (M (i+1)) (prev i)
  play : ∀ i, (M i).Responds (M (i+1)) (prev i)

namespace Run

theorem start {A : Matrix} (h : A.Lost) : ∃ R : Run, R.M 0 = A := by
  let L := {M : Matrix // M.Lost}
  have after (x : L) : ∃ y : L, ∃ f : y.val.I → x.val.I,
      x.val.Extends y.val f ∧ x.val.Responds y.val f := by
    obtain ⟨N,f,a,b,c⟩ := Matrix.next x.property
    exact ⟨⟨N,a⟩,f,b,c⟩
  obtain ⟨next,v⟩ := Classical.axiomOfChoice after
  obtain ⟨f,b⟩ := Classical.axiomOfChoice v
  let chain : Nat → L := Nat.rec ⟨A,h⟩ (fun _ x => next x)
  exact ⟨⟨fun n => (chain n).val,fun n => f (chain n),
    fun n => (b (chain n)).1,fun n => (b (chain n)).2⟩,rfl⟩

variable (R : Run)

def prior (i : Nat) : (j : Nat) → i ≤ j → (R.M j).I → (R.M i).I
  | 0, h => by
    have e : i = 0 := by omega
    subst i
    exact id
  | j+1, h => if e : i = j+1 then e ▸ id else prior i j (by omega) ∘ R.prev j

theorem prior_same (i : Nat) (r : (R.M i).I) :
    R.prior i i (Nat.le_refl i) r = r := by
  cases i with
  | zero => rfl
  | succ n => simp [prior]

theorem prior_step {i j} (h : i ≤ j) (r : (R.M (j+1)).I) :
    R.prior i (j+1) (Nat.le.step h) r = R.prior i j h (R.prev j r) := by
  rw [prior,dif_neg (show i ≠ j+1 by omega)]
  rfl

theorem prior_comp {i j k} (h : i ≤ j) (e : j ≤ k) (r : (R.M k).I) :
    R.prior i j h (R.prior j k e r) = R.prior i k (Nat.le_trans h e) r := by
  induction e with
  | refl => rw [prior_same]
  | step d ih => rw [R.prior_step d,R.prior_step (Nat.le_trans h d),ih]

def tower : Tower where
  rows n := (R.M n).rows
  back := fun {i j} => R.prior i j
  same := R.prior_same
  comp := R.prior_comp

theorem preserve {i j} (h : i ≤ j) {C : (R.M i).Col} (a : (R.M i).Present C) :
    (R.M j).Present (fun r => C (R.prior i j h r)) := by
  induction h with
  | refl => simpa only [prior_same] using a
  | step d ih =>
    simp only [R.prior_step d]
    exact R.keep _ _ ih

/-- Each requested slot is answered at the very next stage by a path
    whose own input columns are either present variables or all Ω. -/
theorem ready (d : Nat) {i} (C : (R.M i).Col) (a : (R.M i).Present C)
    (b : ∀ r, rank (C r) ≤ d) : R.tower.Good (i := i) C := by
  induction d generalizing i with
  | zero =>
    apply Tower.spec.mpr
    intro j h p hp _
    let r := (R.M j).rows.point
    exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (smaller (hp r) 0) (b _))
  | succ d ih =>
    apply Tower.spec.mpr
    intro j h p hp all
    obtain ⟨k,q,v,g⟩ := R.play j _ (R.preserve h a) p hp
    apply Tower.spec.mp (all k) (j+1) (Nat.le_succ j) q
    · intro r
      change q r ∈ paths (slot (p (R.prior j (j+1) (Nat.le_succ j) r)) k)
      have eq := (R.prior_step (Nat.le_refl j) r).trans (R.prior_same j _)
      exact (congrArg (fun y => q r ∈ paths (slot (p y) k)) eq).mpr (v r)
    · intro u
      apply ih _ (g u)
      intro r
      have s := smaller (hp (R.prev j r)) k
      exact Nat.le_trans (Nat.le_of_lt (smaller (v r) u))
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le s (b _)))

theorem fails {A : S} (h : (R.M 0).Opens (fun _ => A)) :
    ¬ R.tower.Good (i := 0) (fun _ => A) := by
  obtain ⟨p,d,a⟩ := h
  intro g
  apply Tower.spec.mp g 0 (Nat.le_refl _) p d
  intro k
  exact R.ready (rank A) _ (a k) (fun r => Nat.le_of_lt (smaller (d r) k))

end Run

def empty : Matrix where
  rows := ⟨Unit,(),[()],fun x => by simp⟩
  width := 0
  ctx _ := []
  len _ := rfl

theorem countermodel {A : S} (h : ¬ Inhab A) :
    ∃ L : Tower, ¬ L.Good (i := 0) (fun _ => A) := by
  have u : ¬ empty.Solves (fun _ => A) := by
    rintro ⟨m,k,d⟩
    exact h ⟨m,k,d ()⟩
  obtain ⟨N,f,l,_,a⟩ := refine_loss u
  obtain ⟨R,e⟩ := Run.start l
  refine ⟨R.tower,R.fails ?_⟩
  rw [e]
  exact a

/-- No bound on rank, number of stages, or number of rows. -/
theorem characterization (A : S) :
    Inhab A ↔ ∀ L : Tower, L.Good (i := 0) (fun _ => A) := by
  refine ⟨Tower.necessary,?_⟩
  intro g
  apply Classical.byContradiction
  intro h
  obtain ⟨L,e⟩ := countermodel h
  exact e (g L)


end FrontierResearch.Boolean
