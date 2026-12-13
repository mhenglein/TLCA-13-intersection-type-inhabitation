import FrontierResearch.Computability.Interpretation
import FrontierResearch.Computability.Graph

namespace FrontierResearch.Computability.Horn

def marks : Tags Node
  | 0 => .tag .value
  | 1 => .tag .leaf
  | 2 => .tag .left
  | 3 => .tag .right
  | _ => .tag .accept

theorem missing : ¬ ∀ x, Canonical x x := by
  intro h
  cases h (.tag .value)

theorem canonical_base : Base Canonical marks := by
  refine ⟨⟨_,canonical_value _,canonical_leaf⟩,?_,?_⟩
  · intro x v
    obtain ⟨u,rfl⟩ := canonical_value_inv v
    exact .value_loop u
  · intro x y a b
    obtain ⟨u,rfl⟩ := canonical_value_inv a
    obtain ⟨v,rfl⟩ := canonical_value_inv b
    exact ⟨_,canonical_value (.node u v),_,_,canonical_treePair_exists u v⟩

theorem decode (σ : Fin 8 → Tree) (p : Pat) (z : Node)
    (h : Rep Canonical marks (fun i => .val (σ i)) p z) :
    z = .val (val free σ p) := by
  induction p generalizing z with
  | var i =>
    obtain ⟨v,e⟩ := h
    exact (canonical_values_only_loops (canonical_value _) v e).symm
  | tip => exact canonical_leaf_inv h.2
  | br p q ip iq =>
    obtain ⟨_,a,b,⟨l,r,d⟩,x,y⟩ := h
    rw [ip a x,iq b y] at d
    obtain ⟨u,v,e,f,g,_⟩ := canonical_treePair_inv (canonical_value _) (canonical_value _) d
    cases e
    cases f
    exact g

theorem marked (x : Tree) : Canonical (.val x) (marks 4) ↔ free.acc x := by
  constructor
  · intro h
    obtain ⟨p,i,o,e,m⟩ := canonical_accept_inv h
    cases e
    exact m
  · match x with
    | .leaf => exact False.elim
    | .node .leaf _ => exact False.elim
    | .node (.node _ _) _ => exact canonical_accepted

theorem possible_sound (σ : Fin 8 → Tree) (p : Pat)
    (h : Possible Canonical marks (fun i => .val (σ i)) p) : free.acc (val free σ p) := by
  obtain ⟨z,r,a⟩ := h
  rw [decode σ p z r] at a
  exact (marked _).mp a

theorem canonical_clauses : ∀ r ∈ rules, Clause Canonical marks r := by
  intro r e ρ v pre z post
  have values (i) := canonical_value_inv (v i)
  let σ := fun i => Classical.choose (values i)
  have eq : ρ = (fun i => .val (σ i)) := funext (fun i => Classical.choose_spec (values i))
  rw [eq] at pre post
  rw [decode σ r.post z post]
  exact (marked _).mpr (free_holds r e σ (fun p m => possible_sound σ p (pre p m)))

theorem free_fold (x : Tree) : fold free x = x := by
  induction x with
  | leaf => rfl
  | node _ _ h k => rw [fold,h,k]; rfl

theorem run_of_valid (x : Tree) (v : (formula x).Valid) : D x := by
  have g := (formula_iff missing marks x).mp (v Node Canonical marks)
  let σ : Fin 8 → Tree := fun _ => .leaf
  have a := possible_sound σ _ (g ⟨canonical_base,canonical_clauses⟩ _)
  rw [query,val_ground,free_fold] at a
  exact (free_iff x).mp a

theorem reduction (x : Tree) : D x ↔ (formula x).Valid :=
  ⟨valid_of_run x,run_of_valid x⟩

theorem controls : (formula constLeaf).Valid ∧ ¬ (formula searchNever).Valid :=
  ⟨valid_of_run _ (eval_constLeaf _),fun v => no_eval_searchNever _ _ (run_of_valid _ v)⟩

end FrontierResearch.Computability.Horn
