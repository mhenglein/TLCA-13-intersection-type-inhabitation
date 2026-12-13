import FrontierResearch.Recursive.Reduction

namespace FrontierResearch.Regular
open Recursive.Syntax Recursive.Conversion Recursive.Reduction

/-- Atoms below b have a root observation. Undefined names observe themselves.
    A recursive definition must have a constructor at its root. -/
structure Table (b : Nat) where
  body : Nat → Ty
  old : ∀ i, i < b → Old b (body i)
  guarded : ∀ i j, i < b → body i = .atom j → i = j

variable {b : Nat} (d : Table b)

def expose : Ty → Ty
  | .atom i => if i < b then d.body i else .atom i
  | .arr A B => .arr A B
  | .meet A B => .meet A B

inductive Layer (R : Ty → Ty → Prop) : Ty → Ty → Prop where
  | leaf (i : Nat) : Layer R (.atom i) (.atom i)
  | arr : R A C → R B D → Layer R (.arr A B) (.arr C D)
  | meet : R A C → R B D → Layer R (.meet A B) (.meet C D)

def Bisim (R : Ty → Ty → Prop) :=
  ∀ A B, R A B → Layer R (expose d A) (expose d B)

/-- Equality of labelled ordered unfoldings by bisimilarity. -/
def TreeEq (A B : Ty) := ∃ R, Bisim d R ∧ R A B

variable {d} {A B : Ty}

theorem unfold_eq (e : TreeEq d A B) :
    Layer (TreeEq d) (expose d A) (expose d B) := by
  obtain ⟨R,h,t⟩ := e
  have sub : ∀ X Y, R X Y → TreeEq d X Y := fun _ _ r => ⟨R,h,r⟩
  generalize ex : expose d A = X
  generalize ey : expose d B = Y
  have l := h A B t
  rw [ex,ey] at l
  cases l with
  | leaf i => exact .leaf i
  | arr f g => exact .arr (sub _ _ f) (sub _ _ g)
  | meet f g => exact .meet (sub _ _ f) (sub _ _ g)

theorem sym (e : TreeEq d A B) : TreeEq d B A := by
  refine ⟨fun X Y => TreeEq d Y X, ?_, e⟩
  intro X Y h
  have l := unfold_eq h
  generalize expose d X = X' at *
  generalize expose d Y = Y' at *
  cases l with
  | leaf i => exact .leaf i
  | arr f g => exact .arr f g
  | meet f g => exact .meet f g

theorem old_expose (d : Table b) (a : Old b A) : Old b (expose d A) := by
  cases A with
  | atom i => change i < b at a; rw [expose,if_pos a]; exact d.old i a
  | arr _ _ | meet _ _ => exact a

theorem expose_new (d : Table b) (a : ¬ Old b A) : expose d A = A := by
  cases A with
  | atom i => exact if_neg a
  | arr _ _ | meet _ _ => rfl

/-- Any fresh leaf is witnessed by a finite path in the original syntax. -/
theorem old_transfer (e : TreeEq d A B) (o : Old b B) : Old b A := by
  induction A generalizing B with
  | atom i =>
    by_cases h : i < b
    · exact h
    have l := unfold_eq e
    rw [expose,if_neg h] at l
    have t := old_expose d o
    generalize expose d B = Y at l t
    cases l
    exact t
  | arr X Y f g =>
    have l := unfold_eq e
    rw [expose] at l
    have t := old_expose d o
    generalize expose d B = Z at l t
    cases l with
    | arr a c => exact ⟨f a t.1,g c t.2⟩
  | meet X Y f g =>
    have l := unfold_eq e
    rw [expose] at l
    have t := old_expose d o
    generalize expose d B = Z at l t
    cases l with
    | meet a c => exact ⟨f a t.1,g c t.2⟩

theorem compatible_tree (e : TreeEq d A B) : Same b A B := by
  induction A generalizing B with
  | atom i =>
    by_cases a : i < b
    · have t := old_transfer (sym e) a
      exact ⟨fun p => False.elim (Nat.not_le_of_lt a p),
             fun p => False.elim (apart t p),
             fun Γ c => ⟨fun _ => old_any t Γ c,fun _ => old_any (A := .atom i) a Γ c⟩⟩
    have l := unfold_eq e
    rw [expose,if_neg a,expose_new d (fun o => a (old_transfer e o))] at l
    cases l
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩
  | arr X Y f g =>
    by_cases o : Old b B
    · have a := old_transfer e o
      exact ⟨fun p => False.elim (apart a p), fun p => False.elim (apart o p),
             fun Γ c => ⟨fun _ => old_any o Γ c,fun _ => old_any a Γ c⟩⟩
    have l := unfold_eq e
    rw [expose_new d o,expose] at l
    cases l with
    | arr u v => exact arrow (f u) (g v)
  | meet X Y f g =>
    by_cases o : Old b B
    · have a := old_transfer e o
      exact ⟨fun p => False.elim (apart a p), fun p => False.elim (apart o p),
             fun Γ c => ⟨fun _ => old_any o Γ c,fun _ => old_any a Γ c⟩⟩
    have l := unfold_eq e
    rw [expose_new d o,expose] at l
    cases l with
    | meet u v =>
      have h := f u
      have k := g v
      refine ⟨?_,?_,fun Γ c => and_congr (h.logic Γ c) (k.logic Γ c)⟩
      · intro p; rw [h.rigid p.1,k.rigid p.2]
      · intro p; rw [h.reverse p.1,k.reverse p.2]

theorem tree_conservative (d : Table b) (p : Clean b A) :
    Closed (TreeEq d) A ↔ Closed Eq A := by
  refine ⟨recover (fun _ _ => compatible_tree) p, ?_⟩
  rintro ⟨m,s,h⟩
  exact ⟨m,s,includeD h⟩

theorem tree_reduction (d : Table b) (A : Ty) :
    Closed Eq A ↔ Closed (TreeEq d) (shift b A) := by
  rw [tree_conservative d (shifted _ _)]
  constructor
  · rintro ⟨m,s,h⟩
    exact ⟨m,s,renameD (fun i => i + b) h⟩
  · rintro ⟨m,s,h⟩
    have t := renameD (fun i => i - b) h
    rw [unshift] at t
    exact ⟨m,s,t⟩

/-- Two distinct names unfolding to the same infinite arrow tree. -/
def twins : Table 2 where
  body i := .arr (.atom i) (.atom i)
  old _ h := ⟨h,h⟩
  guarded _ _ _ e := by cases e

theorem twins_equal : TreeEq twins (.atom 0) (.atom 1) := by
  refine ⟨fun X Y => X = .atom 0 ∧ Y = .atom 1, ?_, ⟨rfl,rfl⟩⟩
  rintro _ _ ⟨rfl,rfl⟩
  exact .arr ⟨rfl,rfl⟩ ⟨rfl,rfl⟩

theorem mixed_different :
    ¬ TreeEq twins (.arr (.atom 0) (.atom 2)) (.arr (.atom 1) (.atom 3)) := by
  intro e
  have l := unfold_eq e
  rw [expose,expose] at l
  cases l with
  | arr _ u =>
    have g := unfold_eq u
    change Layer _ (.atom 2) (.atom 3) at g
    cases g

end FrontierResearch.Regular
