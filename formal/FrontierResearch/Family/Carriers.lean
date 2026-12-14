import FrontierResearch.Family.Assignment

namespace FrontierResearch.Family.Closure.NatDyad
universe u v

/-- The source validity problem at an arbitrary carrier universe. -/
def ValidAt (A : NatDyad) :=
  ∀ (V : Type u) (R : V → V → Prop) (ρ : Nat → V), sat R ρ A

variable {V : Type u} (R : V → V → Prop)

theorem agree_prefix (A : NatDyad) (ρ σ : Nat → V)
    (h : ∀ i, i < A.width → ρ i = σ i) : sat R ρ A ↔ sat R σ A := by
  induction A generalizing ρ σ with
  | rel i j =>
    simp only [sat,h _ (rel_index_lt_left i j),h _ (rel_index_lt_right i j)]
  | imp A B f g =>
    exact imp_congr (f _ _ fun i hi => h i (Nat.lt_of_lt_of_le hi (imp_width_left ..)))
      (g _ _ fun i hi => h i (Nat.lt_of_lt_of_le hi (imp_width_right ..)))
  | all A ih =>
    apply forall_congr'
    intro x
    apply ih
    intro i e
    cases i with
    | zero => rfl
    | succ i => exact h i (Nat.lt_trans (Nat.lt_succ_self _) e)

/-- Finite terms in the target universe. The source relation need not
    admit a small enumeration. -/
inductive Sample : Type v where
  | gen (i : Nat)
  | witness (A : NatDyad) (args : Fin A.width → Sample)

variable (ρ : Nat → V)

noncomputable def pick (A : NatDyad) (σ : Nat → V) : V := by
  classical
  exact if h : ∃ x, ¬ sat R (push x σ) A then h.choose else ρ 0

theorem sufficient (A : NatDyad) (σ : Nat → V)
    (ok : sat R (push (pick R ρ A σ) σ) A) : ∀ x, sat R (push x σ) A := by
  intro x
  apply Classical.byContradiction
  intro h
  have e : ∃ z, ¬ sat R (push z σ) A := ⟨x,h⟩
  rw [pick,dif_pos e] at ok
  exact e.choose_spec ok

noncomputable def value : Sample.{v} → V
  | .gen i => ρ i
  | .witness A args =>
    pick R ρ A (fun i => if h : i < A.width then value (args ⟨i,h⟩) else ρ 0)

theorem test_witness (A : NatDyad) (σ : Nat → Sample.{v})
    (h : ∀ t : Sample.{v}, sat R (push (value R ρ t) (value R ρ ∘ σ)) A) :
    ∀ x, sat R (push x (value R ρ ∘ σ)) A := by
  let t := Sample.witness A (fun i => σ i.val)
  let τ (i : Nat) := if i < A.width then value R ρ (σ i) else ρ 0
  have agree (x : V) : sat R (push x (value R ρ ∘ σ)) A ↔ sat R (push x τ) A := by
    apply agree_prefix
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      have a := Nat.lt_trans (Nat.lt_succ_self _) hi
      simp [push,τ,a]
  intro x
  apply (agree x).mpr
  exact sufficient R ρ A τ ((agree (value R ρ t)).mp (h t)) x

/-- Witness terms suffice in the universal case. Repeated denotations
    are harmless because the language has no equality. -/
theorem sample_sat (A : NatDyad) (σ : Nat → Sample.{v}) :
    sat (fun s t => R (value R ρ s) (value R ρ t)) σ A ↔
      sat R (value R ρ ∘ σ) A := by
  induction A generalizing σ with
  | rel => rfl
  | imp _ _ f g => exact imp_congr (f _) (g _)
  | all A ih =>
    have e (t : Sample.{v}) : value R ρ ∘ push t σ = push (value R ρ t) (value R ρ ∘ σ) := by
      funext i
      cases i <;> rfl
    constructor
    · intro h
      apply test_witness R ρ A σ
      intro t
      rw [← e t]
      exact (ih _).mp (h t)
    · intro h t
      apply (ih _).mpr
      rw [e]
      exact h _

theorem transfer {A : NatDyad} (h : ValidAt.{v} A) : ValidAt.{u} A := by
  intro D Q σ
  have g := (sample_sat Q σ A (Sample.gen.{v})).mp
    (h _ (fun s t => Q (value Q σ s) (value Q σ t)) _)
  exact g

theorem any_carrier (A : NatDyad) : ValidAt.{u} A ↔ A.Valid :=
  ⟨fun h => transfer.{0,u} h,fun h => transfer.{u,0} h⟩

theorem any_closed (A : NatDyad) : ValidAt.{u} A ↔ A.closed.Valid :=
  (any_carrier A).trans (valid_iff_closed A)

end FrontierResearch.Family.Closure.NatDyad
