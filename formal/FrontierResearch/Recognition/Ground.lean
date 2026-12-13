import FrontierResearch.Recognition.Raw

namespace FrontierResearch.Recognition.Curry
open Computability Tree Recursive.Syntax

/-- A conversion is checked by finite evidence supplied with the typing.
    No procedure for testing the relation itself is needed. -/
structure Conversion (R : Ty → Ty → Prop) where
  test : Ty → Ty → Tree → Bool
  correct : ∀ A B, (∃ t, test A B t = true) ↔ R A B

def equality : Conversion Eq :=
  ⟨fun A B _ => decide (A = B), by
    intro A B
    exact ⟨fun ⟨_,h⟩ => of_decide_eq_true h, fun e => ⟨leaf, decide_eq_true e⟩⟩⟩

def noConversion : Conversion (fun _ _ => False) :=
  ⟨fun _ _ _ => false, by simp⟩

structure Link (E : Equations) where
  src : Ty
  dst : Ty
  why : Eqv E src dst

variable {E : Equations} {A B : Ty}

def chain (x y : Link E) : Option (Link E) :=
  if h : x.dst = y.src then some ⟨x.src,y.dst,.trans (h ▸ x.why) y.why⟩ else none

/-- Ground equations allow literal instances, symmetry, transitivity and
    congruence under the two ordered constructors. -/
def link (E : Equations) : Tree → Option (Link E)
  | node (node i a) b =>
    match index i with
    | 0 => if h : (read a,read b) ∈ E then some ⟨read a,read b,.given h⟩ else none
    | 1 => some ⟨read a, read a, .refl⟩
    | 2 => do
      let x ← link E a
      return ⟨x.dst,x.src,.symm x.why⟩
    | 3 => do chain (← link E a) (← link E b)
    | 4 => do
      let x ← link E a
      let y ← link E b
      return ⟨.arr x.src y.src,.arr x.dst y.dst,.arr x.why y.why⟩
    | _ => do
      let x ← link E a
      let y ← link E b
      return ⟨.meet x.src y.src,.meet x.dst y.dst,.meet x.why y.why⟩
  | _ => none

theorem link_complete (d : Eqv E A B) : ∃ t, link E t = some ⟨A,B,d⟩ := by
  induction d with
  | @given a b h => exact ⟨fork 0 (rawCode a) (rawCode b), by simp [fork, link, h]⟩
  | @refl a => exact ⟨fork 1 (rawCode a) leaf, by simp [fork, link]⟩
  | symm _ f =>
    obtain ⟨x,h⟩ := f
    exact ⟨fork 2 x leaf, by simp [fork, link, h]⟩
  | trans _ _ f g =>
    obtain ⟨x,h⟩ := f
    obtain ⟨y,e⟩ := g
    exact ⟨fork 3 x y, by simp [fork, link, h, e, chain]⟩
  | arr _ _ f g =>
    obtain ⟨x,h⟩ := f
    obtain ⟨y,e⟩ := g
    exact ⟨fork 4 x y, by simp [fork, link, h, e]⟩
  | meet _ _ f g =>
    obtain ⟨x,h⟩ := f
    obtain ⟨y,e⟩ := g
    exact ⟨fork 5 x y, by simp [fork, link, h, e]⟩

def ground (E : Equations) : Conversion (Eqv E) where
  test A B t := match link E t with
    | none => false
    | some x => decide (A = x.src ∧ B = x.dst)
  correct A B := by
    constructor
    · rintro ⟨t,h⟩
      split at h
      · contradiction
      · rename_i x _
        obtain ⟨rfl,rfl⟩ := of_decide_eq_true h
        exact x.why
    · intro d
      obtain ⟨t,h⟩ := link_complete d
      exact ⟨t, by simp [h]⟩

end FrontierResearch.Recognition.Curry
