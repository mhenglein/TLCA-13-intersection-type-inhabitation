import FrontierResearch.Boolean.Comparison
import FrontierResearch.Boolean.FirstOrder

universe u
namespace FrontierResearch.Boolean

/-- A closed sentence. It contains the nontriviality guard, so its
    validity ranges over all algebras of the published signature. -/
def firstOrder (A : S) : FirstOrder.Formula 0 :=
  FirstOrder.guard (FirstOrder.compile (sentence A))

theorem first_order_reduction (A : S) :
    Rules.Inhab A ↔ FirstOrder.ValidAll.{u} (firstOrder A) :=
  (algebra_reduction A).trans (FirstOrder.first_order_reduction _).symm

/-- Only the supplied checker and the two finite syntax translations run.
    No construction of a model is part of the algorithm. -/
def viaValidity (check : FirstOrder.Formula 0 → Bool) (A : S) : Bool :=
  check (firstOrder A)

theorem viaValidity_correct (check : FirstOrder.Formula 0 → Bool)
    (ok : ∀ p, check p = true ↔ FirstOrder.ValidAll.{u} p) (A : S) :
    viaValidity check A = true ↔ Rules.Inhab A :=
  (ok _).trans (first_order_reduction A).symm

namespace Controls
open Rules

def singletonBA : BA.{0} where
  El := Unit
  zero := ()
  one := ()
  inf _ _ := ()
  sup _ _ := ()
  compl _ := ()
  inf_comm _ _ := rfl
  sup_comm _ _ := rfl
  inf_dist _ _ _ := rfl
  sup_dist _ _ _ := rfl
  inf_one _ := rfl
  sup_zero _ := rfl
  inf_compl _ := rfl
  sup_compl _ := rfl

/-- In the trivial algebra an empty tuple partitions 1. With no children,
    this makes the unguarded sentence false, even though it is true in
    every nontrivial algebra. -/
theorem guard_needed :
    FirstOrder.ValidAll.{0} (FirstOrder.guard (FirstOrder.compile (.split [] 0 Fin.elim0))) ∧
    ¬ FirstOrder.ValidAll.{0} (FirstOrder.compile (.split [] 0 Fin.elim0)) := by
  refine ⟨(FirstOrder.first_order_reduction _).mpr no_labels,?_⟩
  intro v
  have u := (FirstOrder.compileAt_correct singletonBA (.split [] 0 Fin.elim0)
    (n := 0) (r := 1) Fin.elim0 (fun _ => .one)).mp (v singletonBA)
  have h : singletonBA.Split [] (n := 1) (fun _ => singletonBA.one) Fin.elim0 :=
    ⟨⟨fun _ ne => False.elim (ne rfl),fun i => Fin.elim0 i⟩,
      fun _ j => Fin.elim0 j⟩
  exact u Fin.elim0 h (fun i => Fin.elim0 i)

theorem unused_piece :
    ¬ FirstOrder.ValidAll.{u} (FirstOrder.guard (FirstOrder.compile (.split [0,0] 0 Fin.elim0))) :=
  fun h => empty_slot ((FirstOrder.first_order_reduction _).mp h)

/-- A parent index outside the old labels cannot carry a nonzero piece. -/
theorem wrong_parent :
    FirstOrder.ValidAll.{u} (FirstOrder.guard (FirstOrder.compile (.split [1] 0 Fin.elim0))) := by
  apply (FirstOrder.first_order_reduction _).mpr
  apply (Formula.valid_iff _).mp
  intro L j _ d h
  have a := h (L.rows j).point
  cases e : d (L.rows j).point <;> simp [e] at a

def boolBA : BA.{0} where
  El := Bool
  zero := false
  one := true
  inf := (· && ·)
  sup := (· || ·)
  compl := (! ·)
  inf_comm := by decide
  sup_comm := by decide
  inf_dist := by decide
  sup_dist := by decide
  inf_one := by decide
  sup_zero := by decide
  inf_compl := by decide
  sup_compl := by decide

/-- With two occurrences under the same parent, let just the first
    piece be nonzero. Even this two-element algebra refutes the test. -/
theorem bool_refutes :
    ¬ FirstOrder.Formula.Holds boolBA Fin.elim0
      (FirstOrder.guard (FirstOrder.compile (.split [0,0] 0 Fin.elim0))) := by
  intro v
  have raw := v (show boolBA.zero ≠ boolBA.one by exact Bool.false_ne_true)
  have h := (FirstOrder.compileAt_correct boolBA (.split [0,0] 0 Fin.elim0)
    (n := 0) (r := 1) Fin.elim0 (fun _ => .one)).mp raw
  let y : Fin [0,0].length → boolBA.El := fun j => decide (j.val = 0)
  have s : boolBA.Split [0,0] (n := 1) (fun _ => boolBA.one) y := by
    unfold BA.Split BA.Part BA.Hit
    dsimp [boolBA,y]
    decide
  exact h y s (fun i => Fin.elim0 i)

theorem output_controls :
    FirstOrder.ValidAll.{u} (firstOrder T) ∧ ¬ FirstOrder.ValidAll.{u} (firstOrder Ty.w) ∧
    FirstOrder.ValidAll.{u} (firstOrder (Ty.arr (Ty.arr (Ty.arr Ty.w Ty.w) Ty.w) Ty.w)) ∧
    ¬ FirstOrder.ValidAll.{u} (firstOrder pairType) := by
  unfold firstOrder
  simp only [FirstOrder.first_order_reduction]
  exact algebra_controls

end Controls
end FrontierResearch.Boolean
