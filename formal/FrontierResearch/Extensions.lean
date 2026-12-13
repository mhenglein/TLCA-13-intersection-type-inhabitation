import FrontierResearch.TwoNames.Corollary

namespace FrontierResearch.Extensions
open Recursive.Syntax
open Rules (Sys Tm Universal Scoped)
open TwoNames (a b equations tree target)
open Family (Dyad)

/- 0 and 1 are the new atoms. The original ω, φ, Ω have codes 2, 3, 4.
   The original system determines which of these last three exist. -/
def letter (s : Sys) (i : Nat) : Prop :=
  i < 2 ∨ i = 2 ∨ (i = 3 ∧ s ≠ .Sc) ∨ (i = 4 ∧ Universal s)

abbrev Legal (s : Sys) := All (letter s)

variable {s : Sys}

def old : Rules.Ty s → Ty
  | .w => .atom 2
  | .phi _ => .atom 3
  | .top _ => .atom 4
  | .meet C D => .meet (old C) (old D)
  | .arr C D => .arr (old C) (old D)

theorem old_legal (C : Rules.Ty s) : Legal s (old C) := by
  induction C with
  | w => exact .inr (.inl rfl)
  | phi p => exact .inr (.inr (.inl ⟨rfl,p⟩))
  | top u => exact .inr (.inr (.inr ⟨rfl,u⟩))
  | meet _ _ f g | arr _ _ f g => exact ⟨f,g⟩

/-- Include the entire old preorder and close its structural rules over the
    larger alphabet. Only the old constants receive the old atomic laws. -/
inductive Order (s : Sys) : Ty → Ty → Prop where
  | base {C D : Rules.Ty s} : Rules.Sub C D → Order s (old C) (old D)
  | refl : Legal s A → Order s A A
  | trans : Order s A B → Order s B C → Order s A C
  | left : Legal s A → Legal s B → Order s (.meet A B) A
  | right : Legal s A → Legal s B → Order s (.meet A B) B
  | pair : Order s C A → Order s C B → Order s C (.meet A B)
  | variance : Order s C A → Order s B D → Order s (.arr A B) (.arr C D)
  | dist : Legal s A → Legal s B → Legal s C →
      Order s (.meet (.arr A B) (.arr A C)) (.arr A (.meet B C))
  | greatest : Universal s → Legal s A → Order s A (.atom 4)

theorem Order.legal {A B} (h : Order s A B) : Legal s A ∧ Legal s B := by
  induction h with
  | base _ => exact ⟨old_legal _,old_legal _⟩
  | refl u => exact ⟨u,u⟩
  | trans _ _ f g => exact ⟨f.1,g.2⟩
  | left u v => exact ⟨⟨u,v⟩,u⟩
  | right u v => exact ⟨⟨u,v⟩,v⟩
  | pair _ _ f g => exact ⟨f.1,f.2,g.2⟩
  | variance _ _ f g => exact ⟨⟨f.2,g.1⟩,f.1,g.2⟩
  | dist a b c => exact ⟨⟨⟨a,b⟩,a,c⟩,a,b,c⟩
  | greatest u a => exact ⟨a,old_legal (.top u)⟩

/-- Conversion is on the result of a typing, as in TLCA 11. -/
inductive Has (s : Sys) (R : OneAtom.Relation) : Ctx → Tm → Ty → Prop where
  | var : Γ[i]? = some A → Legal s A → Has s R Γ (.var i) A
  | lam : Legal s A → Has s R (A :: Γ) m B → Has s R Γ (.lam m) (.arr A B)
  | app : Has s R Γ m (.arr A B) → Has s R Γ n A → Has s R Γ (.app m n) B
  | both : Has s R Γ m A → Has s R Γ m B → Has s R Γ m (.meet A B)
  | sub : Has s R Γ m A → Order s A B → Has s R Γ m B
  | any : Universal s → Has s R Γ m (.atom 4)
  | conv : Has s R Γ m A → R A B → Legal s B → Has s R Γ m B

def Inhab (s : Sys) (R : OneAtom.Relation) (A : Ty) :=
  ∃ m, Scoped 0 m ∧ Has s R [] m A

variable {A B : Ty} {Γ : Ctx} {m : Tm} {R : OneAtom.Relation}

theorem Has.legal (h : Has s R Γ m A) : Legal s A := by
  induction h with
  | var _ u | conv _ _ u _ => exact u
  | lam u _ i => exact ⟨u,i⟩
  | app _ _ f _ => exact f.2
  | both _ _ f g => exact ⟨f,g⟩
  | sub _ o _ => exact o.legal.2
  | any u => exact old_legal (.top u)

theorem fresh (s : Sys) (h : Old 2 A) : Legal s A := by
  induction A with
  | atom _ => exact Or.inl h
  | arr _ _ f g | meet _ _ f g => exact ⟨f h.1,g h.2⟩

/-- No conversion is needed in a positive proof. -/
theorem lift_bare (s : Sys) (R : OneAtom.Relation)
    (d : OneAtom.Local TwoNames.Two (fun _ _ => False) Γ m A) : Has s R Γ m A := by
  induction d with
  | var h a => exact .var h (fresh s a)
  | lam a _ f => exact .lam (fresh s a) f
  | app _ _ f g => exact .app f g
  | both _ _ f g => exact .both f g
  | left _ f => exact .sub f (.left f.legal.1 f.legal.2)
  | right _ f => exact .sub f (.right f.legal.1 f.legal.2)
  | conv _ h _ _ => cases h

theorem forward (s : Sys) (R : OneAtom.Relation) {F : Dyad 0} (v : F.Valid) :
    Inhab s R (target F) := by
  obtain ⟨t,c,h⟩ := (TwoNames.no_conversion F).mp v
  exact ⟨t,c,lift_bare s R h⟩

abbrev C := Rules.Ty .CDZ
theorem univ : Universal .CDZ := trivial
def high : C := .top trivial
def other : C := .phi (by intro h; cases h)

def erase : Ty → C
  | .atom 0 => .w
  | .atom 1 => other
  | .atom (_+2) => high
  | .arr X Y => .arr (erase X) (erase Y)
  | .meet X Y => .meet (erase X) (erase Y)

/-- Every old type, including every old function type, becomes top. -/
theorem high_old (T : Rules.Ty s) : Rules.Sub high (erase (old T)) := by
  induction T with
  | w | phi _ | top _ => exact .refl
  | meet _ _ f g => exact .pair f g
  | arr _ _ _ g => exact .trans (.etaTop univ) (.variance (.greatest univ) g)

theorem order (d : Order s A B) : Rules.Sub (erase A) (erase B) := by
  induction d with
  | base _ => exact .trans (.greatest univ) (high_old _)
  | refl _ => exact .refl
  | trans _ _ f g => exact .trans f g
  | left _ _ => exact .left
  | right _ _ => exact .right
  | pair _ _ f g => exact .pair f g
  | variance _ _ f g => exact .variance f g
  | dist _ _ _ => exact .dist
  | greatest _ _ => exact .greatest univ

def Respects (R : OneAtom.Relation) :=
  ∀ {X Y}, R X Y → Rules.Sub (erase X) (erase Y)

/-- The comparison covers mixed types, including new names in old domains. -/
theorem congruent {E : Equations}
    (h : ∀ X Y, (X,Y) ∈ E → Rules.Sub (erase X) (erase Y) ∧ Rules.Sub (erase Y) (erase X))
    (d : Eqv E A B) : Rules.Sub (erase A) (erase B) ∧ Rules.Sub (erase B) (erase A) := by
  induction d with
  | given e => exact h _ _ e
  | refl => exact ⟨.refl,.refl⟩
  | symm _ f => exact f.symm
  | trans _ _ f g => exact ⟨.trans f.1 g.1,.trans g.2 f.2⟩
  | arr _ _ f g => exact ⟨.variance f.2 g.1,.variance f.1 g.2⟩
  | meet _ _ f g =>
    exact ⟨.pair (.trans .left f.1) (.trans .right g.1),
           .pair (.trans .left f.2) (.trans .right g.2)⟩

theorem ground : Respects (Eqv equations) := by
  have p : Sys.CDZ ≠ .Sc := by intro h; cases h
  intro X Y d
  refine (congruent ?_ d).1
  intro L M h
  simp only [equations,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have e : Rules.Sub (erase a) (erase (.arr b a)) := .hlOut p (.inr rfl)
    exact ⟨.pair e (.trans e (.variance (.wPhi p) .refl)),
      .trans .left (.hlIn p (.inr rfl))⟩
  · exact ⟨.phiOut p,.phiIn p⟩

theorem trees : Respects tree :=
  fun h => ground (TwoNames.tree_ground h)

theorem reflect (c : Respects R) (h : Has s R Γ m A) :
    Rules.Has (Γ.map erase) m (erase A) := by
  induction h with
  | var e _ => exact .var (by rw [List.getElem?_map,e]; rfl)
  | lam _ _ f => exact .lam f
  | app _ _ f g => exact .app f g
  | both _ _ f g => exact .both f g
  | sub _ u f => exact .sub f (order u)
  | any _ => exact .any univ
  | conv _ e _ f => exact .sub f (c e)

theorem compile (F : Family.Form) (v : Nat → Bool) :
    erase (TwoNames.write (F.ty Family.hl v)) = F.ty Family.cdz v := by
  induction F generalizing v with
  | test e => simp only [Family.Form.ty]; split <;> rfl
  | gate b F G f g => simp only [Family.Form.ty,TwoNames.write,erase,a,f,g]

theorem read_target (F : Dyad 0) :
    erase (target F) = Family.problem Family.cdz F := by
  unfold target Family.problem Family.target
  simp only [TwoNames.write,erase,a,compile]

theorem reduction (s : Sys) (c : Respects R) (F : Dyad 0) :
    F.Valid ↔ Inhab s R (target F) := by
  refine ⟨forward s R,?_⟩
  rintro ⟨t,k,h⟩
  have u := reflect c h
  rw [read_target] at u
  exact (Family.cdz_iff F).mpr ⟨t,k,u⟩

theorem ground_iff (s : Sys) (F : Dyad 0) :
    F.Valid ↔ Inhab s (Eqv equations) (target F) := reduction s ground F

theorem trees_iff (s : Sys) (F : Dyad 0) :
    F.Valid ↔ Inhab s tree (target F) := reduction s trees F

theorem input (s : Sys) (F : Dyad 0) : Legal s (target F) :=
  fresh s (TwoNames.input F)

theorem positive (s : Sys) (R : OneAtom.Relation) : Inhab s R (.arr a a) := by
  obtain ⟨t,k,d⟩ := TwoNames.basic
  exact ⟨t,k,lift_bare s R d⟩

theorem impossible (s : Sys) (c : Respects R) : ¬ Inhab s R a := by
  rintro ⟨t,k,d⟩
  exact Control.negative .CDZ Family.cdz.h ⟨t,k,reflect c d⟩

theorem negative (s : Sys) : (¬ Inhab s (Eqv equations) a) ∧ (¬ Inhab s tree a) :=
  ⟨impossible s ground, impossible s trees⟩

end FrontierResearch.Extensions
