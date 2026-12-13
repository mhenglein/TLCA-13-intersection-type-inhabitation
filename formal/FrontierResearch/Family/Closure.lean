import FrontierResearch.Family.Reduction
import FrontierResearch.Extensions

namespace FrontierResearch.Family

namespace Closure

/-! Unrestricted natural-number de Bruijn dyadic syntax. -/

inductive NatDyad where
  | rel (i j : Nat)
  | imp (A B : NatDyad)
  | all (A : NatDyad)

namespace NatDyad

def push {V : Type _} (x : V) (ρ : Nat → V) : Nat → V
  | 0 => x
  | i + 1 => ρ i

def sat {V : Type _} (R : V → V → Prop) (ρ : Nat → V) : NatDyad → Prop
  | .rel i j => R (ρ i) (ρ j)
  | .imp A B => sat R ρ A → sat R ρ B
  | .all A => ∀ x, sat R (push x ρ) A

def Valid (A : NatDyad) : Prop :=
  ∀ (V : Type) (R : V → V → Prop) (ρ : Nat → V), sat R ρ A

def width : NatDyad → Nat
  | .rel i j => max i j + 1
  | .imp A B => max A.width B.width
  | .all A => A.width

theorem rel_index_lt_left (i j : Nat) :
    i < (NatDyad.rel i j).width := by
  simp only [width]
  exact Nat.lt_succ_of_le (Nat.le_max_left _ _)

theorem rel_index_lt_right (i j : Nat) :
    j < (NatDyad.rel i j).width := by
  simp only [width]
  exact Nat.lt_succ_of_le (Nat.le_max_right _ _)

theorem imp_width_left (A B : NatDyad) :
    A.width ≤ (NatDyad.imp A B).width := by
  simp only [width]
  exact Nat.le_max_left _ _

theorem imp_width_right (A B : NatDyad) :
    B.width ≤ (NatDyad.imp A B).width := by
  simp only [width]
  exact Nat.le_max_right _ _

theorem width_pos (A : NatDyad) : 0 < A.width := by
  induction A with
  | rel i j => simp [width]
  | imp A B ihA ihB => exact Nat.lt_of_lt_of_le ihA (Nat.le_max_left _ _)
  | all A ih => exact ih

def embed : (n d : Nat) → (A : NatDyad) → A.width ≤ n → Dyad (n + d)
  | _n, _d, .rel i j, h =>
      .rel ⟨i, Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (rel_index_lt_left i j) h) (Nat.le_add_right _ _)
        ⟩
        ⟨j, Nat.lt_of_lt_of_le
          (Nat.lt_of_lt_of_le (rel_index_lt_right i j) h) (Nat.le_add_right _ _)
          ⟩
  | n, d, .imp A B, h =>
      .imp (embed n d A (Nat.le_trans (imp_width_left A B) h))
        (embed n d B (Nat.le_trans (imp_width_right A B) h))
  | n, d, .all A, h =>
      .all (embed n (d + 1) A h)

def close : (n : Nat) → Dyad n → Dyad 0
  | 0, A => A
  | n + 1, A => close n (.all A)

def closed (A : NatDyad) : Dyad 0 :=
  close A.width (embed A.width 0 A (Nat.le_refl _))

def Agrees {V : Type} {n : Nat} (ρ : Nat → V) (v : Fin n → V) : Prop :=
  ∀ i, v i = ρ i.val

theorem agrees_push {V : Type} {n : Nat} {ρ : Nat → V} {v : Fin n → V}
    (h : Agrees ρ v) (x : V) :
    Agrees (NatDyad.push x ρ) (Dyad.push x v) := by
  intro ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ i =>
    simpa [NatDyad.push, Dyad.push] using
      h ⟨i, Nat.lt_of_succ_lt_succ hi⟩

theorem embed_sat {V : Type} (R : V → V → Prop)
    (n d : Nat) (A : NatDyad) (h : A.width ≤ n)
    (ρ : Nat → V) (v : Fin (n + d) → V) (ha : Agrees ρ v) :
    Dyad.sat R (NatDyad.embed n d A h) v ↔ NatDyad.sat R ρ A := by
  induction A generalizing n d ρ v with
  | rel i j =>
    simp only [NatDyad.embed, Dyad.sat, NatDyad.sat]
    rw [ha ⟨i, by
      exact Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (NatDyad.rel_index_lt_left i j) h)
        (Nat.le_add_right _ _)
      ⟩,
      ha ⟨j, by
        exact Nat.lt_of_lt_of_le
          (Nat.lt_of_lt_of_le (NatDyad.rel_index_lt_right i j) h)
          (Nat.le_add_right _ _)
        ⟩]
  | imp A B ihA ihB =>
    simp only [NatDyad.embed, Dyad.sat, NatDyad.sat]
    rw [ihA n d (Nat.le_trans (NatDyad.imp_width_left A B) h) ρ v ha,
      ihB n d (Nat.le_trans (NatDyad.imp_width_right A B) h) ρ v ha]
  | all A ih =>
    simp only [NatDyad.embed, Dyad.sat, NatDyad.sat]
    constructor
    · intro e x
      exact (ih n (d + 1) h (NatDyad.push x ρ) (Dyad.push x v)
        (NatDyad.agrees_push ha x)).mp (e x)
    · intro e x
      exact (ih n (d + 1) h (NatDyad.push x ρ) (Dyad.push x v)
        (NatDyad.agrees_push ha x)).mpr (e x)

def tail {V : Type} {n : Nat} (v : Fin (n + 1) → V) : Fin n → V :=
  fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem push_zero_tail {V : Type} {n : Nat} (v : Fin (n + 1) → V) :
    Dyad.push (v ⟨0, Nat.zero_lt_succ _⟩) (tail v) = v := by
  funext ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ i => rfl

theorem close_sat (R : V → V → Prop) :
    ∀ (n : Nat) (A : Dyad n),
      Dyad.sat R (close n A) Fin.elim0 ↔
        ∀ v : Fin n → V, Dyad.sat R A v := by
  intro n
  induction n with
  | zero =>
    intro A
    change Dyad.sat R A Fin.elim0 ↔ _
    constructor
    · intro h v
      have e : v = Fin.elim0 := by
        funext i
        exact Fin.elim0 i
      simpa [e] using h
    · intro h
      exact h Fin.elim0
  | succ n ih =>
    intro A
    rw [close, ih]
    simp only [Dyad.sat]
    constructor
    · intro h v
      have hv := h (tail v) (v ⟨0, Nat.zero_lt_succ _⟩)
      rw [← push_zero_tail v]
      exact hv
    · intro h v x
      exact h (Dyad.push x v)

def extend {V : Type} {n : Nat} (dflt : V) (v : Fin n → V) : Nat → V :=
  fun i => if h : i < n then v ⟨i, h⟩ else dflt

theorem agrees_extend {V : Type} {n : Nat} (dflt : V) (v : Fin n → V) :
    Agrees (extend dflt v) v := by
  intro i
  simp [extend, i.isLt]

def restrict {V : Type} {n : Nat} (ρ : Nat → V) : Fin n → V :=
  fun i => ρ i.val

theorem agrees_restrict {V : Type} {n : Nat} (ρ : Nat → V) :
    Agrees ρ (restrict (n := n) ρ) := by
  intro i
  rfl

theorem valid_closed_at (A : NatDyad) (V : Type) (R : V → V → Prop) :
    (∀ ρ : Nat → V, NatDyad.sat R ρ A) ↔
      Dyad.sat R (NatDyad.closed A) Fin.elim0 := by
  change (∀ ρ : Nat → V, NatDyad.sat R ρ A) ↔
    Dyad.sat R
      (NatDyad.close A.width
        (NatDyad.embed A.width 0 A (Nat.le_refl _))) Fin.elim0
  rw [NatDyad.close_sat]
  constructor
  · intro h v
    let dflt : V := v ⟨0, NatDyad.width_pos A⟩
    exact (NatDyad.embed_sat R A.width 0 A (Nat.le_refl _)
      (NatDyad.extend dflt v) v (NatDyad.agrees_extend dflt v)).mpr
      (h (NatDyad.extend dflt v))
  · intro h ρ
    have e := h (NatDyad.restrict (n := A.width) ρ)
    exact (NatDyad.embed_sat R A.width 0 A (Nat.le_refl _)
      ρ (NatDyad.restrict (n := A.width) ρ)
      (NatDyad.agrees_restrict ρ)).mp e

theorem valid_iff_closed (A : NatDyad) :
    NatDyad.Valid A ↔ Dyad.Valid (NatDyad.closed A) := by
  constructor
  · intro h V hV R
    exact (NatDyad.valid_closed_at A V R).mp (h V R)
  · intro h V R ρ
    exact ((NatDyad.valid_closed_at A V R).mpr (h V ⟨ρ 0⟩ R)) ρ

theorem family_iff {s : Rules.Sys} (z : Kit s) (A : NatDyad) :
    NatDyad.Valid A ↔ Rules.Inhab (problem z (NatDyad.closed A)) := by
  exact (NatDyad.valid_iff_closed A).trans (Family.reduction z _)

theorem hl_iff (A : NatDyad) :
    NatDyad.Valid A ↔ Rules.Inhab (problem hl (NatDyad.closed A)) := by
  exact (NatDyad.valid_iff_closed A).trans (Family.hl_iff (NatDyad.closed A))

theorem cdz_iff (A : NatDyad) :
    NatDyad.Valid A ↔ Rules.Inhab (problem cdz (NatDyad.closed A)) := by
  exact (NatDyad.valid_iff_closed A).trans (Family.cdz_iff (NatDyad.closed A))

theorem dhm_iff (A : NatDyad) :
    NatDyad.Valid A ↔ Rules.Inhab (problem dhm (NatDyad.closed A)) := by
  exact (NatDyad.valid_iff_closed A).trans (Family.dhm_iff (NatDyad.closed A))

theorem two_names_ground_iff (A : NatDyad) :
    NatDyad.Valid A ↔
      OneAtom.InAlphabet TwoNames.Two (Recursive.Syntax.Eqv TwoNames.equations)
        (TwoNames.target (NatDyad.closed A)) := by
  exact (NatDyad.valid_iff_closed A).trans (TwoNames.ground_iff (NatDyad.closed A))

theorem two_names_trees_iff (A : NatDyad) :
    NatDyad.Valid A ↔
      OneAtom.InAlphabet TwoNames.Two TwoNames.tree
        (TwoNames.target (NatDyad.closed A)) := by
  exact (NatDyad.valid_iff_closed A).trans (TwoNames.trees_iff (NatDyad.closed A))

theorem two_names_any_ground {i E} (h : Recursive.Syntax.Bounded i E)
    (A : NatDyad) :
    NatDyad.Valid A ↔
      Recursive.Syntax.Closed (Recursive.Syntax.Eqv E)
        (TwoNames.one i (NatDyad.closed A)) := by
  exact (NatDyad.valid_iff_closed A).trans
    (TwoNames.any_ground h (NatDyad.closed A))

theorem two_names_any_tree {i} (d : Regular.Table i) (A : NatDyad) :
    NatDyad.Valid A ↔
      Recursive.Syntax.Closed (Regular.TreeEq d)
        (TwoNames.one i (NatDyad.closed A)) := by
  exact (NatDyad.valid_iff_closed A).trans
    (TwoNames.any_tree d (NatDyad.closed A))

theorem extensions_ground_iff (s : Rules.Sys) (A : NatDyad) :
    NatDyad.Valid A ↔
      Extensions.Inhab s (Recursive.Syntax.Eqv TwoNames.equations)
        (TwoNames.target (NatDyad.closed A)) := by
  exact (NatDyad.valid_iff_closed A).trans
    (Extensions.ground_iff s (NatDyad.closed A))

theorem extensions_trees_iff (s : Rules.Sys) (A : NatDyad) :
    NatDyad.Valid A ↔
      Extensions.Inhab s TwoNames.tree (TwoNames.target (NatDyad.closed A)) := by
  exact (NatDyad.valid_iff_closed A).trans
    (Extensions.trees_iff s (NatDyad.closed A))

namespace Controls

def holePositive : NatDyad :=
  .imp (.rel 0 2) (.rel 0 2)

def holeNegative : NatDyad := .rel 0 2

def bindingPositive : NatDyad :=
  .all (.imp (.rel 0 1) (.rel 0 1))

def bindingNegative : NatDyad := .all (.rel 0 1)

theorem hole_positive : NatDyad.Valid holePositive := by
  intro V R ρ h
  exact h

theorem hole_closed_positive :
    Dyad.Valid (NatDyad.closed holePositive) :=
  (NatDyad.valid_iff_closed holePositive).mp hole_positive

theorem hole_negative : ¬ NatDyad.Valid holeNegative := by
  intro h
  have e := h Bool (fun _ _ => False) (fun _ => false)
  exact e

theorem hole_closed_negative :
    ¬ Dyad.Valid (NatDyad.closed holeNegative) := by
  intro h
  exact hole_negative ((NatDyad.valid_iff_closed holeNegative).mpr h)

theorem binding_positive : NatDyad.Valid bindingPositive := by
  intro V R ρ x h
  exact h

theorem binding_closed_positive :
    Dyad.Valid (NatDyad.closed bindingPositive) :=
  (NatDyad.valid_iff_closed bindingPositive).mp binding_positive

theorem binding_negative : ¬ NatDyad.Valid bindingNegative := by
  intro h
  have e := h Bool (fun x y => x = true ∧ y = true) (fun _ => false)
  have f := e false
  simp [NatDyad.sat, NatDyad.push] at f

theorem binding_closed_negative :
    ¬ Dyad.Valid (NatDyad.closed bindingNegative) := by
  intro h
  exact binding_negative ((NatDyad.valid_iff_closed bindingNegative).mpr h)

end Controls

end NatDyad

end Closure

end FrontierResearch.Family
