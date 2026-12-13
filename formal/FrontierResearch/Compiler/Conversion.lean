import FrontierResearch.Compiler.Alphabet

namespace FrontierResearch.Compiler
open Computability Recursive.Syntax
open Recognition.Curry (read read_raw)

/-- A finite theory may serve many headers. Its semantic interpretation may
    depend on the header whose correctness we are proving. Only the selected
    header has to recover the requested relation. -/
structure Implements (L : Theory) (k : Tree) (R : OneAtom.Relation) where
  rel : Tree → OneAtom.Relation
  extra : Nat → Tree → Prop := fun _ _ => False
  atInput : rel k = R
  sound : ∀ (allowed : Ty → Prop) (order : OneAtom.Relation)
    (has : Tree → Ctx → Rules.Tm → Ty → Prop),
    Models (Meaning.interpret ⟨read, allowed, order, rel, has, extra⟩) L
  complete : ∀ {M : Model}, Models M L → ∀ {a b}, R a b →
    M (convert k (rawCode a) (rawCode b))

def noConversion : Implements [] .leaf (fun _ _ => False) where
  rel := fun _ _ _ => False
  atInput := rfl
  sound := fun _ _ _ => models_nil
  complete := by intros; contradiction

open Pat in
def equality : Theory := [⟨P.convert (var 0) (var 1) (var 1),[]⟩]

def ordinary : Implements equality .leaf Eq where
  rel := fun _ => Eq
  atInput := rfl
  sound := by
    intro _ _ _
    simp only [equality,models_cons,models_nil,and_true,Valid,Require]
    exact fun _ => rfl
  complete := by
    intro M h a b e
    subst b
    simp only [equality,models_cons,models_nil,and_true,Valid,Require] at h
    exact h (bind [.leaf,rawCode a])

def pairs : Tree → Equations
  | .leaf => []
  | .node p ps => (read (fst p),read (snd p)) :: pairs ps

@[simp] theorem pairs_header (E : Equations) : pairs (equationsHeader E) = E := by
  induction E with
  | nil => rfl
  | cons p ps ih => cases p; simp [pairs,equationsHeader,fst,snd,ih]

/-- Membership of a pair in a finite list. Also used for bisimulations. -/
def member (k a b : Tree) := aux 0 (.node k (.node a b))

def P.member (k a b : Pat) := P.aux 0 (.node k (.node a b))

open Pat in
def membership : Theory :=
  let k := var 0
  let a := var 1
  let b := var 2
  [⟨P.member (node (node a b) k) a b,[]⟩,
   ⟨P.member (node (var 3) k) a b,[P.member k a b]⟩]

variable {M : Model}

def inPairs (x : Tree) :=
  (read (fst (snd x)), read (snd (snd x))) ∈ pairs (fst x)

theorem membership_sound (h : ∀ x, M (aux 0 x) ↔ inPairs x) : Models M membership := by
  simp only [membership,models_cons,models_nil,and_true,Valid,Require]
  constructor
  · intro v
    apply (h _).mpr
    exact List.mem_cons_self ..
  · intro v d
    apply (h _).mpr
    exact List.mem_cons_of_mem _ ((h _).mp d)

theorem member_intro {E : Equations} {a b} (h : Models M membership)
    (e : (a,b) ∈ E) : M (member (equationsHeader E) (rawCode a) (rawCode b)) := by
  simp only [membership,models_cons,models_nil,and_true,Valid,Require] at h
  induction e with
  | head rest => exact h.1 (bind [equationsHeader rest,rawCode a,rawCode b])
  | @tail p rest _ ih =>
    exact h.2 (bind [equationsHeader rest,rawCode a,rawCode b,.node (rawCode p.1) (rawCode p.2)]) ih

open Pat in
def groundRules : Theory :=
  let k := var 0
  let a := var 1
  let b := var 2
  let c := var 3
  let d := var 4
  let r := P.convert k
  membership ++
   [⟨r a b,[P.member k a b]⟩,
    ⟨r a a,[]⟩,
    ⟨r b a,[r a b]⟩,
    ⟨r a c,[r a b,r b c]⟩,
    ⟨r (P.arr a b) (P.arr c d),[r a c,r b d]⟩,
    ⟨r (P.meet a b) (P.meet c d),[r a c,r b d]⟩]

def ground (E : Equations) : Implements groundRules (equationsHeader E) (Eqv E) where
  rel := fun k => Eqv (pairs k)
  extra := fun _ => inPairs
  atInput := by rw [pairs_header]
  sound := by
    intro _ _ _
    simp only [groundRules,models_append,models_cons,models_nil,and_true,Valid,Require]
    exact ⟨membership_sound (fun _ => Iff.rfl),fun _ d => Eqv.given d,
      fun _ => Eqv.refl,fun _ e => Eqv.symm e,fun _ f g => Eqv.trans f g,
      fun _ f g => Eqv.arr f g,fun _ f g => Eqv.meet f g⟩
  complete := by
    intro M h a b e
    simp only [groundRules,models_append,models_cons,models_nil,and_true,Valid,Require] at h
    obtain ⟨mem,given,refl,symm,trans,arr,meet⟩ := h
    let k := equationsHeader E
    induction e with
    | @given a b d => exact given (bind [k,rawCode a,rawCode b]) (member_intro mem d)
    | @refl a => exact refl (bind [k,rawCode a])
    | @symm a b _ f => exact symm (bind [k,rawCode a,rawCode b]) f
    | @trans a b c _ _ f g => exact trans (bind [k,rawCode a,rawCode b,rawCode c]) f g
    | @arr a c b d _ _ f g => exact arr (bind [k,rawCode a,rawCode b,rawCode c,rawCode d]) f g
    | @meet a c b d _ _ f g => exact meet (bind [k,rawCode a,rawCode b,rawCode c,rawCode d]) f g

end FrontierResearch.Compiler
