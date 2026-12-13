import FrontierResearch.Boolean.Comparison
import FrontierResearch.Boolean.FirstOrder

namespace FrontierResearch.Boolean

/-- A closed sentence. It contains the nontriviality guard, so its
    validity ranges over all algebras of the published signature. -/
def firstOrder (A : S) : FirstOrder.Formula 0 :=
  FirstOrder.guard (FirstOrder.compile (sentence A))

theorem first_order_reduction (A : S) :
    Rules.Inhab A ↔ FirstOrder.ValidAll (firstOrder A) :=
  (algebra_reduction A).trans (FirstOrder.first_order_reduction _).symm

/-- Only the supplied checker and the two finite syntax translations run.
    No construction of a model is part of the algorithm. -/
def viaValidity (check : FirstOrder.Formula 0 → Bool) (A : S) : Bool :=
  check (firstOrder A)

theorem viaValidity_correct (check : FirstOrder.Formula 0 → Bool)
    (ok : ∀ p, check p = true ↔ FirstOrder.ValidAll p) (A : S) :
    viaValidity check A = true ↔ Rules.Inhab A :=
  (ok _).trans (first_order_reduction A).symm

namespace Controls
open Rules

def singletonBA : BA where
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
    FirstOrder.ValidAll (FirstOrder.guard (FirstOrder.compile (.split [] 0 Fin.elim0))) ∧
    ¬ FirstOrder.ValidAll (FirstOrder.compile (.split [] 0 Fin.elim0)) := by
  refine ⟨(FirstOrder.first_order_reduction _).mpr no_labels,?_⟩
  intro v
  have u := (FirstOrder.compileAt_correct singletonBA (.split [] 0 Fin.elim0)
    (n := 0) (r := 1) Fin.elim0 (fun _ => .one)).mp (v singletonBA)
  have h : singletonBA.Split [] (n := 1) (fun _ => singletonBA.one) Fin.elim0 :=
    ⟨⟨fun _ ne => False.elim (ne rfl),fun i => Fin.elim0 i⟩,
      fun _ j => Fin.elim0 j⟩
  exact u Fin.elim0 h (fun i => Fin.elim0 i)

theorem unused_piece :
    ¬ FirstOrder.ValidAll (FirstOrder.guard (FirstOrder.compile (.split [0,0] 0 Fin.elim0))) :=
  fun h => empty_slot ((FirstOrder.first_order_reduction _).mp h)

theorem output_controls :
    FirstOrder.ValidAll (firstOrder T) ∧ ¬ FirstOrder.ValidAll (firstOrder Ty.w) ∧
    FirstOrder.ValidAll (firstOrder (Ty.arr (Ty.arr (Ty.arr Ty.w Ty.w) Ty.w) Ty.w)) ∧
    ¬ FirstOrder.ValidAll (firstOrder pairType) := by
  unfold firstOrder
  simp only [FirstOrder.first_order_reduction]
  exact algebra_controls

end Controls
end FrontierResearch.Boolean
