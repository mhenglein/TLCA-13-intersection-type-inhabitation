import FrontierResearch.Regular

namespace FrontierResearch.OneAtom
open Recursive.Syntax Recursive.Conversion Recursive.Machine Recursive.Model
open Rules (Tm)

def word (a : Nat) : Nat → Ty
  | 0 => .atom a
  | n+1 => .arr (.atom a) (word a n)

/-- Distinct tag domains suffice. Each tag ends at a bare atom. -/
def encode (a : Nat) : Ty → Ty
  | .atom i => .meet (.atom a) (.arr (word a i) (.atom a))
  | .arr x y => .arr (encode a x) (encode a y)
  | .meet x y => .meet (encode a x) (encode a y)

variable {a i j : Nat} {Γ : Ctx} {A B : Ty} {m : Tm}

theorem word_inj (e : word a i = word a j) : i = j := by
  induction i generalizing j with
  | zero => cases j <;> simp_all [word]
  | succ i ih =>
    cases j with
    | zero => simp [word] at e
    | succ j => exact congrArg Nat.succ (ih (Ty.arr.inj e).2)

theorem composite (a i : Nat) (A : Ty) : encode a A ≠ .atom i := by
  cases A <;> simp [encode]

theorem injective (e : encode a A = encode a B) : A = B := by
  induction A generalizing B with
  | atom i =>
    cases B with
    | atom j =>
      have h := (Ty.arr.inj (Ty.meet.inj e).2).1
      exact congrArg Ty.atom (word_inj h)
    | meet X Y => exact False.elim (composite a a X (Ty.meet.inj e).1.symm)
    | arr => simp [encode] at e
  | arr X Y f g =>
    cases B with
    | arr P Q =>
      obtain ⟨r,s⟩ := Ty.arr.inj e
      rw [f r,g s]
    | _ => simp [encode] at e
  | meet X Y f g =>
    cases B with
    | meet P Q =>
      obtain ⟨r,s⟩ := Ty.meet.inj e
      rw [f r,g s]
    | atom i => exact False.elim (composite a a X (Ty.meet.inj e).1)
    | arr => simp [encode] at e

theorem word_only (a i : Nat) : All (fun j => j = a) (word a i) := by
  induction i with
  | zero => exact rfl
  | succ _ ih => exact ⟨rfl,ih⟩

theorem only (a : Nat) (A : Ty) : All (fun j => j = a) (encode a A) := by
  induction A with
  | atom i => exact ⟨rfl,word_only a i,rfl⟩
  | arr _ _ f g | meet _ _ f g => exact ⟨f,g⟩

theorem forward (a : Nat) (h : Der Eq Γ m A) :
    Der Eq (Γ.map (encode a)) m (encode a A) := by
  induction h with
  | var v => exact .var (by rw [List.getElem?_map,v]; rfl)
  | lam _ f => exact .lam f
  | app _ _ f g => exact .app f g
  | both _ _ f g => exact .both f g
  | left _ f => exact .left f
  | right _ f => exact .right f
  | conv _ u f => cases u; exact f

/-- Every arrow at a neutral subject has one of two sources. A bare atom
    carries no information. Only the arrow half of a tag identifies it. -/
def Origin (a : Nat) (Γ : Ctx) (m : Tm) : Ty → Prop
  | .atom _ => True
  | .meet A B => Origin a Γ m A ∧ Origin a Γ m B
  | .arr X Y =>
    (∃ i, X = word a i ∧ Y = .atom a ∧ Der Eq Γ m (.atom i)) ∨
    (∃ A B, X = encode a A ∧ Y = encode a B ∧ Der Eq Γ m (.arr A B))

theorem origin (a : Nat) (t : Der Eq Γ m A) : Origin a Γ m (encode a A) := by
  induction A with
  | atom i => exact ⟨True.intro,.inl ⟨i,rfl,rfl,t⟩⟩
  | arr X Y => exact .inr ⟨X,Y,rfl,rfl,t⟩
  | meet _ _ f g => exact ⟨f (.left t),g (.right t)⟩

theorem decode (o : Origin a Γ m (encode a A)) : Der Eq Γ m A := by
  induction A with
  | atom i =>
    rcases o.2 with ⟨j,h,_,t⟩|⟨X,Y,_,e,_⟩
    · cases word_inj h; exact t
    · exact False.elim (composite a a Y e.symm)
  | arr _ Y =>
    rcases o with ⟨_,_,e,_⟩|⟨_,_,h,k,t⟩
    · exact False.elim (composite a a Y e)
    · cases injective h; cases injective k; exact t
  | meet _ _ f g => exact .both (f o.1) (g o.2)

end FrontierResearch.OneAtom
