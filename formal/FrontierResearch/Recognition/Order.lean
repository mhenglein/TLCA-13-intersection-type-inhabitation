import FrontierResearch.Recognition.Sample
import FrontierResearch.Rules

namespace FrontierResearch.Recognition
open Computability Tree Rules

deriving instance DecidableEq for Sys
deriving instance DecidableEq for Ty
deriving instance DecidableEq for Tm

instance (s : Sys) : Decidable (Universal s) := by
  cases s <;> unfold Universal <;> exact inferInstanceAs (Decidable _)

variable {s : Sys}

/-- Natural labels use the right spine, so every tree is a possible label. -/
def index : Tree → Nat
  | leaf => 0
  | node _ t => index t + 1

@[simp] theorem index_numeral (i : Nat) : index (numeral i) = i := by
  induction i <;> simp [index,numeral, *]

/-- Read the public type tree directly into the chosen alphabet.
    The fallback also covers malformed trees in guessed certificates. -/
def readPublic {D : Type} (letter : Nat → D) (arrow inter : D → D → D) : Tree → D
  | node leaf i => letter (index i)
  | node (node leaf leaf) (node a b) =>
      arrow (readPublic letter arrow inter a) (readPublic letter arrow inter b)
  | node (node leaf (node leaf leaf)) (node a b) =>
      inter (readPublic letter arrow inter a) (readPublic letter arrow inter b)
  | _ => letter 0

def typeTree : Ty s → Tree
  | .w => leaf
  | .phi _ => node leaf leaf
  | .top _ => node leaf (node leaf leaf)
  | .arr A B => node (node leaf (typeTree A)) (typeTree B)
  | .meet A B => node (node (node leaf leaf) (typeTree A)) (typeTree B)

/-- This private certificate alphabet is separate from the public input code.
    A forbidden constant in a guess defaults to ω. -/
def readType (s : Sys) : Tree → Ty s
  | leaf => .w
  | node leaf leaf => if p : s ≠ .Sc then .phi p else .w
  | node leaf (node _ _) => if u : Universal s then .top u else .w
  | node (node leaf a) b => .arr (readType s a) (readType s b)
  | node (node (node _ _) a) b => .meet (readType s a) (readType s b)

@[simp] theorem read_type (A : Ty s) : readType s (typeTree A) = A := by
  induction A with
  | phi p => simp [typeTree,readType,p]
  | top u => simp [typeTree,readType,u]
  | _ => simp [typeTree,readType, *]

/-- The checker computes both ends of an inequality. The proof field is erased. -/
structure Edge (s : Sys) where
  src : Ty s
  dst : Ty s
  why : Sub src dst

def axiomEdge (s : Sys) (i : Nat) (A B C : Ty s) : Option (Edge s) :=
  match i with
  | 0 => some ⟨A,A,.refl⟩
  | 1 => some ⟨.meet A B,A,.left⟩
  | 2 => some ⟨.meet A B,B,.right⟩
  | 3 => some ⟨.meet (.arr A B) (.arr A C), .arr A (.meet B C), .dist⟩
  | 4 => if u : Universal s then some ⟨A,.top u,.greatest u⟩ else none
  | 5 => if u : Universal s then some ⟨.top u,.arr (.top u) (.top u),.etaTop u⟩ else none
  | 6 => if p : s ≠ .Sc then some ⟨.w,.phi p,.wPhi p⟩ else none
  | 7 => if p : s ≠ .Sc then some ⟨.arr .w (.phi p),.phi p,.phiIn p⟩ else none
  | 8 => if p : s ≠ .Sc then some ⟨.phi p,.arr .w (.phi p),.phiOut p⟩ else none
  | 9 => if h : s = .HL ∨ s = .CDZ then
      if p : s ≠ .Sc then some ⟨.arr (.phi p) .w,.w,.hlIn p h⟩ else none
    else none
  | 10 => if h : s = .HL ∨ s = .CDZ then
      if p : s ≠ .Sc then some ⟨.w,.arr (.phi p) .w,.hlOut p h⟩ else none
    else none
  | 11 => if h : s = .Sc ∨ s = .DHM then
      if u : Universal s then some ⟨.arr (.top u) .w,.w,.scIn u h⟩ else none
    else none
  | 12 => if h : s = .Sc ∨ s = .DHM then
      if u : Universal s then some ⟨.w,.arr (.top u) .w,.scOut u h⟩ else none
    else none
  | 13 => if h : s = .HR then
      if p : s ≠ .Sc then some ⟨.meet (.arr (.phi p) (.phi p)) (.arr .w .w),.w,.iIn p h⟩ else none
    else none
  | _ => if h : s = .HR then
      if p : s ≠ .Sc then some ⟨.w,.meet (.arr (.phi p) (.phi p)) (.arr .w .w),.iOut p h⟩ else none
    else none

def combine (i : Nat) (x y : Edge s) : Option (Edge s) :=
  match i with
  | 0 => if h : x.dst = y.src then some ⟨x.src,y.dst,.trans (h ▸ x.why) y.why⟩ else none
  | 1 => if h : x.src = y.src then some ⟨x.src,.meet x.dst y.dst,.pair x.why (h.symm ▸ y.why)⟩ else none
  | _ => some ⟨.arr x.dst y.src,.arr x.src y.dst,.variance x.why y.why⟩

def order (s : Sys) : Tree → Option (Edge s)
  | node leaf (node i (node a (node b c))) =>
    axiomEdge s (index i) (readType s a) (readType s b) (readType s c)
  | node (node i p) q => do
    let x ← order s p
    let y ← order s q
    combine (index i) x y
  | _ => none

def basis (i : Nat) (a b c : Tree := leaf) :=
  node leaf (node (numeral i) (node a (node b c)))

def fork (i : Nat) (p q : Tree) := node (node (numeral i) p) q

theorem order_complete {A B : Ty s} (d : Sub A B) :
    ∃ t, order s t = some ⟨A, B, d⟩ := by
  induction d with
  | @refl A => exact ⟨basis 0 (typeTree A), by simp [basis,order,axiomEdge]⟩
  | @left A B => exact ⟨basis 1 (typeTree A) (typeTree B), by simp [basis,order,axiomEdge]⟩
  | @right A B => exact ⟨basis 2 (typeTree A) (typeTree B), by simp [basis,order,axiomEdge]⟩
  | @dist A B C =>
    exact ⟨basis 3 (typeTree A) (typeTree B) (typeTree C), by simp [basis,order,axiomEdge]⟩
  | @greatest A u => exact ⟨basis 4 (typeTree A), by simp [basis,order,axiomEdge,u]⟩
  | etaTop u => exact ⟨basis 5, by simp [basis,order,axiomEdge,u]⟩
  | wPhi p => exact ⟨basis 6, by simp [basis,order,axiomEdge,p]⟩
  | phiIn p => exact ⟨basis 7, by simp [basis,order,axiomEdge,p]⟩
  | phiOut p => exact ⟨basis 8, by simp [basis,order,axiomEdge,p]⟩
  | hlIn p h => exact ⟨basis 9, by simp [basis,order,axiomEdge,h,p]⟩
  | hlOut p h => exact ⟨basis 10, by simp [basis,order,axiomEdge,h,p]⟩
  | scIn u h => exact ⟨basis 11, by simp [basis,order,axiomEdge,h,u]⟩
  | scOut u h => exact ⟨basis 12, by simp [basis,order,axiomEdge,h,u]⟩
  | iIn p h => exact ⟨basis 13, by simp [basis,order,axiomEdge,h]⟩
  | iOut p h => exact ⟨basis 14, by simp [basis,order,axiomEdge,h]⟩
  | trans _ _ f g =>
    obtain ⟨x,hx⟩ := f
    obtain ⟨y,hy⟩ := g
    exact ⟨fork 0 x y, by simp [fork,order,hx,hy,combine]⟩
  | pair _ _ f g =>
    obtain ⟨x,hx⟩ := f
    obtain ⟨y,hy⟩ := g
    exact ⟨fork 1 x y, by simp [fork,order,hx,hy,combine]⟩
  | variance _ _ f g =>
    obtain ⟨x,hx⟩ := f
    obtain ⟨y,hy⟩ := g
    exact ⟨fork 2 x y, by simp [fork,order,hx,hy,combine]⟩

end FrontierResearch.Recognition
