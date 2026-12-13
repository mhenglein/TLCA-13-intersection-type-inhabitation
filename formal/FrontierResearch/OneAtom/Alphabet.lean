import FrontierResearch.OneAtom.Decode

namespace FrontierResearch.OneAtom
open Recursive.Syntax Recursive.Conversion Recursive.Reduction
open Rules (Tm Scoped)

abbrev Relation := Ty → Ty → Prop

/-- D with a specified alphabet. An input type enters at lookup, abstraction
    or conversion. The remaining rules preserve membership automatically. -/
inductive Local (p : Nat → Prop) (R : Relation) : Ctx → Tm → Ty → Prop where
  | var : Γ[i]? = some A → All p A → Local p R Γ (.var i) A
  | lam : All p A → Local p R (A :: Γ) m B → Local p R Γ (.lam m) (.arr A B)
  | app : Local p R Γ m (.arr A B) → Local p R Γ n A → Local p R Γ (.app m n) B
  | both : Local p R Γ m A → Local p R Γ m B → Local p R Γ m (.meet A B)
  | left : Local p R Γ m (.meet A B) → Local p R Γ m A
  | right : Local p R Γ m (.meet A B) → Local p R Γ m B
  | conv : Local p R Γ m A → R A B → All p B → Local p R Γ m B

def InAlphabet (p : Nat → Prop) (R : Relation) (A : Ty) :=
  ∃ m, Scoped 0 m ∧ Local p R [] m A

variable {a : Nat} {Γ : Ctx} {m : Tm} {A B : Ty} {p : Nat → Prop} {R S : Relation}

theorem local_result (d : Local p R Γ m A) : All p A := by
  induction d with
  | var _ h | conv _ _ h _ => exact h
  | lam h _ k | both _ _ h k => exact ⟨h,k⟩
  | left _ h => exact h.1
  | app _ _ h _ | right _ h => exact h.2

theorem forget (sub : ∀ A B, R A B → S A B) (d : Local p R Γ m A) :
    Der S Γ m A := by
  induction d with
  | var h _ => exact .var h
  | lam _ _ f => exact .lam f
  | app _ _ f g => exact .app f g
  | both _ _ f g => exact .both f g
  | left _ f => exact .left f
  | right _ f => exact .right f
  | conv _ e _ f => exact .conv f (sub _ _ e)

theorem inLanguage (good : p a) (A : Ty) : All p (encode a A) := by
  suffices ∀ T, All (fun j => j = a) T → All p T from this _ (only _ _)
  intro T
  induction T with
  | atom i => intro h; cases (show i = a from h); exact good
  | arr _ _ f g | meet _ _ f g => exact fun h => ⟨f h.1,g h.2⟩

theorem local_forward (good : p a) (h : Der Eq Γ m A) :
    Local p R (Γ.map (encode a)) m (encode a A) := by
  induction h with
  | var v => exact .var (by rw [List.getElem?_map,v]; rfl) (inLanguage good _)
  | lam _ f => exact .lam (inLanguage good _) f
  | app _ _ f g => exact .app f g
  | both _ _ f g => exact .both f g
  | left _ f => exact .left f
  | right _ f => exact .right f
  | conv _ u f => cases u; exact f

/-- The forward proof uses no conversions. The reverse proof may thus allow
    any local conversion included in the unrestricted theory. -/
theorem restricted (good : p a) (ok : ∀ A B, R A B → Same a A B) (A : Ty) :
    Closed Eq A ↔ InAlphabet p R (encode a A) := by
  constructor
  · rintro ⟨t,s,d⟩
    exact ⟨t,s,local_forward good d⟩
  · rintro ⟨t,s,d⟩
    exact recover_code ok ⟨t,s,forget (fun _ _ => id) d⟩

theorem singleton (a : Nat) (A : Ty) :
    Closed Eq A ↔ InAlphabet (fun i => i = a) Eq (encode a A) :=
  restricted (R := Eq) (p := fun i => i = a) (a := a) rfl (by intro X Y e; cases e; exact ⟨fun _ => rfl,fun _ => rfl,fun _ _ => Iff.rfl⟩) A

theorem ground_finite {E} (b : Bounded a E) (A : Ty) :
    Closed Eq A ↔ InAlphabet (fun i => i ≤ a) (Eqv E) (encode a A) :=
  restricted (p := fun i => i ≤ a) (Nat.le_refl a) (fun _ _ => compatible b) A

theorem trees_finite (d : Regular.Table a) (A : Ty) :
    Closed Eq A ↔ InAlphabet (fun i => i ≤ a) (Regular.TreeEq d) (encode a A) :=
  restricted (R := Regular.TreeEq d) (p := fun i => i ≤ a) (Nat.le_refl a) (fun _ _ => Regular.compatible_tree) A

/-- Even the theory labels can be left out of all typing judgments. -/
theorem ground_singleton {E} (b : Bounded a E) (A : Ty) :
    Closed Eq A ↔ InAlphabet (fun i => i = a) (Eqv E) (encode a A) :=
  restricted (R := Eqv E) (p := fun i => i = a) (a := a) rfl (fun _ _ => compatible b) A

theorem trees_singleton (d : Regular.Table a) (A : Ty) :
    Closed Eq A ↔ InAlphabet (fun i => i = a) (Regular.TreeEq d) (encode a A) :=
  restricted (R := Regular.TreeEq d) (p := fun i => i = a) (a := a)
    rfl (fun _ _ => Regular.compatible_tree) A

/-- Collapse would wrongly admit the encoded type 0 → 1. -/
def Truth : Ty → Prop
  | .atom i => i = 0
  | .arr A B => Truth A → Truth B
  | .meet A B => Truth A ∧ Truth B

theorem truth (d : Der Eq Γ m A) (u : ∀ B ∈ Γ, Truth B) : Truth A := by
  induction d with
  | var v => exact u _ (List.mem_of_getElem? v)
  | lam _ f =>
    intro h
    apply f
    intro C e
    rcases List.mem_cons.mp e with rfl | v
    · exact h
    · exact u _ v
  | app _ _ f g => exact f u (g u)
  | both _ _ f g => exact ⟨f u,g u⟩
  | left _ f => exact (f u).1
  | right _ f => exact (f u).2
  | conv _ e f => cases e; exact f u

theorem mismatch (a : Nat) : ¬ Closed Eq (encode a (.arr (.atom 0) (.atom 1))) := by
  intro h
  obtain ⟨_,_,d⟩ := (ordinary a _).mpr h
  cases (show 1 = (0 : Nat) from truth d (by intro _ v; cases v) rfl)

/-- The positive direction also works with no conversion available at all. -/
theorem positive (a : Nat) :
    InAlphabet (fun i => i = a) (fun _ _ => False) (encode a (.arr (.atom 0) (.atom 0))) :=
  ⟨Rules.ident,Nat.zero_lt_succ _,local_forward (p := fun i => i = a) (a := a)
    (Γ := []) (m := Rules.ident) (A := .arr (.atom 0) (.atom 0)) rfl (.lam (.var rfl))⟩

theorem negative (a : Nat) : ¬ Closed Eq (encode a (.atom 0)) :=
  fun h => atom_no 0 ((ordinary a _).mpr h)

end FrontierResearch.OneAtom
