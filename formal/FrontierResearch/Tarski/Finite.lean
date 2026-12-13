import FrontierResearch.Boolean.Decision

namespace FrontierResearch.Tarski

/-- An effective cover, with no condition on repetitions. -/
class Enum (α : Type) where
  items : List α
  mem : ∀ x, x ∈ items

open Enum
variable {α β : Type}

instance : Enum Bool := ⟨[false,true],fun x => by cases x <;> simp⟩
instance : Enum Unit := ⟨[()],fun _ => by simp⟩
instance (n : Nat) : Enum (Fin n) := ⟨List.finRange n,List.mem_finRange⟩

instance [Enum α] [Enum β] : Enum (α × β) where
  items := items.flatMap fun x => items.map (x, ·)
  mem := by
    rintro ⟨x,y⟩
    exact List.mem_flatMap.mpr ⟨x,mem _,List.mem_map.mpr ⟨y,mem _,rfl⟩⟩

def all [Enum α] (p : α → Bool) : Bool := items.all p
def someOf [Enum α] (p : α → Bool) : Bool := items.any p

@[simp] theorem all_iff [Enum α] (p : α → Bool) :
    all p = true ↔ ∀ x, p x = true := by simp [all,mem]
@[simp] theorem someOf_iff [Enum α] (p : α → Bool) :
    someOf p = true ↔ ∃ x, p x = true := by simp [someOf,mem]

instance (priority := low) enumForall [Enum α] (p : α → Prop) [DecidablePred p] :
    Decidable (∀ x, p x) :=
  decidable_of_iff (all (fun x => decide (p x)) = true) (by simp)

instance (priority := low) enumExists [Enum α] (p : α → Prop) [DecidablePred p] :
    Decidable (∃ x, p x) :=
  decidable_of_iff (someOf (fun x => decide (p x)) = true) (by simp)

instance (priority := low) funEq [Enum α] [DecidableEq β] : DecidableEq (α → β) :=
  fun f g => decidable_of_iff (∀ x, f x = g x) ⟨funext,fun e x => congrFun e x⟩

private def tables [DecidableEq α] [Enum β] (b : β) : List α → List (α → β)
  | [] => [fun _ => b]
  | x :: xs => (tables b xs).flatMap fun f =>
      items.map fun y z => if z = x then y else f z

private theorem tables_cover [DecidableEq α] [Enum β] (b : β) (f : α → β) (l : List α) :
    ∃ g ∈ tables b l, ∀ x ∈ l, g x = f x := by
  induction l with
  | nil => exact ⟨_,List.mem_singleton_self _,by simp⟩
  | cons a l ih =>
    obtain ⟨g,h,k⟩ := ih
    refine ⟨_,List.mem_flatMap.mpr ⟨g,h,List.mem_map.mpr ⟨f a,mem _,rfl⟩⟩,?_⟩
    intro x hx
    split
    · next e => rw [e]
    · next e => exact k _ ((List.mem_cons.mp hx).resolve_left e)

instance [Enum α] [DecidableEq α] [Enum β] [Inhabited β] : Enum (α → β) where
  items := tables default items
  mem f := by
    obtain ⟨g,h,k⟩ := tables_cover default f items
    exact (funext (fun i => k i (mem i))) ▸ h

/-- A finite space packaged for recursion on quantifier depth. -/
structure Space where
  T : Type
  cover : Enum T
  eq : DecidableEq T
  point : T

instance (A : Space) : Enum A.T := A.cover
instance (A : Space) : DecidableEq A.T := A.eq
instance (A : Space) : Inhabited A.T := ⟨A.point⟩

def space (α : Type) [Enum α] [DecidableEq α] [Inhabited α] : Space :=
  ⟨α,inferInstance,inferInstance,default⟩

end FrontierResearch.Tarski
