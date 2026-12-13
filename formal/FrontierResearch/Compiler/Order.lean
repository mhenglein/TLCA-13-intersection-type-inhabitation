import FrontierResearch.Compiler.Common

namespace FrontierResearch.Compiler
open Computability
open Rules (Sys Universal)
variable {M : Model} {s : Sys}

/- Structural rules over the available alphabet. Legality guards matter
    for enlarged systems, where a fresh name need not be an old type. -/
open Pat in
def structuralRules (s : Sys) (top : Tree) : Theory :=
  let a := var 0
  let b := var 1
  let c := var 2
  let d := var 3
  [⟨P.below a a, [P.legal a]⟩,
   ⟨P.below (P.meet a b) a, [P.legal a,P.legal b]⟩,
   ⟨P.below (P.meet a b) b, [P.legal a,P.legal b]⟩,
   ⟨P.below a c, [P.below a b,P.below b c]⟩,
   ⟨P.below c (P.meet a b), [P.below c a,P.below c b]⟩,
   ⟨P.below (P.arr a b) (P.arr c d), [P.below c a,P.below b d]⟩,
   ⟨P.below (P.meet (P.arr a b) (P.arr a c)) (P.arr a (P.meet b c)),
        [P.legal a,P.legal b,P.legal c]⟩] ++
  whenTrue (Universal s) [⟨P.below a (quote top), [P.legal a]⟩]

structure Structural (M : Model) (s : Sys) (t : Tree) : Prop where
  refl : ∀ {a}, M (legal a) → M (below a a)
  left : ∀ {a b}, M (legal a) → M (legal b) → M (below (meet a b) a)
  right : ∀ {a b}, M (legal a) → M (legal b) → M (below (meet a b) b)
  trans : ∀ {a b c}, M (below a b) → M (below b c) → M (below a c)
  pair : ∀ {c a b}, M (below c a) → M (below c b) → M (below c (meet a b))
  variance : ∀ {c a b d}, M (below c a) → M (below b d) → M (below (arr a b) (arr c d))
  dist : ∀ {a b c}, M (legal a) → M (legal b) → M (legal c) →
    M (below (meet (arr a b) (arr a c)) (arr a (meet b c)))
  greatest : ∀ {a}, Universal s → M (legal a) → M (below a t)

theorem structural_iff {t : Tree} :
    Models M (structuralRules s t) ↔ Structural M s t := by
  simp only [structuralRules, models_append, models_cons, models_nil, models_when,
    and_true, Valid, Require, P.below, P.tag, Pat.eval, eval_quote]
  constructor
  · rintro ⟨⟨r,l,h,tr,p,v,d⟩,g⟩
    exact {
      refl := fun {a} => r (bind [a])
      left := fun {a b} => l (bind [a,b])
      right := fun {a b} => h (bind [a,b])
      trans := fun {a b c} => tr (bind [a,b,c])
      pair := fun {c a b} => p (bind [a,b,c])
      variance := fun {c a b d} => v (bind [a,b,c,d])
      dist := fun {a b c} => d (bind [a,b,c])
      greatest := fun {a} u => g u (bind [a]) }
  · intro h
    exact ⟨⟨fun _ => h.refl,fun _ => h.left,fun _ => h.right,
            fun _ => h.trans,fun _ => h.pair,fun _ => h.variance,fun _ => h.dist⟩,
            fun u _ => h.greatest u⟩


abbrev Encoding (s : Sys) := Rules.Ty s → Tree

/-- Carry the original inequality to prevent accidentally adding extra
    laws when choosing a system-specific finite list. -/
def fact (code : Encoding s) (e : Recognition.Edge s) : Clause :=
  ⟨quote (below (code e.src) (code e.dst)), []⟩

def constants (s : Sys) (code : Encoding s) : Theory :=
  let rule := fact code
  (if u : Universal s then [rule ⟨_,_,.etaTop u⟩] else []) ++
  (if p : s ≠ .Sc then
    [rule ⟨_,_,.wPhi p⟩,rule ⟨_,_,.phiIn p⟩,rule ⟨_,_,.phiOut p⟩] ++
    (if h : s = .HL ∨ s = .CDZ then [rule ⟨_,_,.hlIn p h⟩,rule ⟨_,_,.hlOut p h⟩] else []) ++
    (if h : s = .HR then [rule ⟨_,_,.iIn p h⟩,rule ⟨_,_,.iOut p h⟩] else [])
   else []) ++
  (if u : Universal s then
    (if h : s = .Sc ∨ s = .DHM then [rule ⟨_,_,.scIn u h⟩,rule ⟨_,_,.scOut u h⟩] else [])
   else [])

theorem valid_fact {code : Encoding s} {e} :
    Valid M (fact code e) ↔ M (below (code e.src) (code e.dst)) := by
  simp only [Valid, fact, Require, eval_quote]
  exact ⟨fun h => h (bind []), fun h _ => h⟩

theorem constants_sound (code : Encoding s)
    (h : ∀ (a b : Rules.Ty s), Rules.Sub a b → M (below (code a) (code b))) :
    Models M (constants s code) := by
  have v (e : Recognition.Edge s) : Valid M (fact code e) := valid_fact.mpr (h _ _ e.why)
  unfold constants
  dsimp only
  simp only [models_append]
  refine ⟨⟨?_,?_⟩,?_⟩
  · split <;> simp [models_cons, v]
  · split
    · simp only [models_append,models_cons,v,models_nil,true_and]
      constructor <;> split <;> simp [models_cons,v]
    · exact models_nil
  · split
    · split <;> simp [models_cons,v]
    · exact models_nil

structure RealizesOrder (M : Model) (s : Sys) (code : Encoding s) (t : Tree) : Prop where
  basic : Structural M s t
  special : Models M (constants s code)
  legalType : ∀ a, M (legal (code a))
  arrow : ∀ a b, code (.arr a b) = arr (code a) (code b)
  intersection : ∀ a b, code (.meet a b) = meet (code a) (code b)
  top : ∀ u, code (.top u) = t

theorem RealizesOrder.complete {code : Encoding s} {t A B}
    (h : RealizesOrder M s code t) (d : Rules.Sub A B) : M (below (code A) (code B)) := by
  have e := h.special
  simp only [constants,models_append] at e
  obtain ⟨⟨univ,phi⟩,sc⟩ := e
  induction d with
  | refl => exact h.basic.refl (h.legalType _)
  | trans _ _ f g => exact h.basic.trans f g
  | left => rw [h.intersection]; exact h.basic.left (h.legalType _) (h.legalType _)
  | right => rw [h.intersection]; exact h.basic.right (h.legalType _) (h.legalType _)
  | pair _ _ f g => rw [h.intersection]; exact h.basic.pair f g
  | variance _ _ f g => rw [h.arrow,h.arrow]; exact h.basic.variance f g
  | dist =>
    simp only [h.arrow,h.intersection]
    exact h.basic.dist (h.legalType _) (h.legalType _) (h.legalType _)
  | greatest u => rw [h.top]; exact h.basic.greatest u (h.legalType _)
  | etaTop u => simp only [dif_pos u,models_cons,valid_fact] at univ; exact univ.1
  | wPhi p => simp only [dif_pos p,models_append,models_cons,valid_fact] at phi; exact phi.1.1.1
  | phiIn p => simp only [dif_pos p,models_append,models_cons,valid_fact] at phi; exact phi.1.1.2.1
  | phiOut p => simp only [dif_pos p,models_append,models_cons,valid_fact] at phi; exact phi.1.1.2.2.1
  | hlIn p z => simp only [dif_pos p,models_append,dif_pos z,models_cons,valid_fact] at phi; exact phi.1.2.1
  | hlOut p z => simp only [dif_pos p,models_append,dif_pos z,models_cons,valid_fact] at phi; exact phi.1.2.2.1
  | iIn p z => simp only [dif_pos p,models_append,dif_pos z,models_cons,valid_fact] at phi; exact phi.2.1
  | iOut p z => simp only [dif_pos p,models_append,dif_pos z,models_cons,valid_fact] at phi; exact phi.2.2.1
  | scIn u z => simp only [dif_pos u,dif_pos z,models_cons,valid_fact] at sc; exact sc.1
  | scOut u z => simp only [dif_pos u,dif_pos z,models_cons,valid_fact] at sc; exact sc.2.1

end FrontierResearch.Compiler
