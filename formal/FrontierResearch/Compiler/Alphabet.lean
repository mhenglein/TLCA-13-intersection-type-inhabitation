import FrontierResearch.Compiler.Indexed
import FrontierResearch.Recognition.Extended

namespace FrontierResearch.Compiler
open Computability Recursive.Syntax
open Recognition.Curry (read read_raw)
variable {M : Model} {p : Nat → Prop}

def restore (s : Rules.Sys) : Ty → Rules.Ty s
  | .atom n => restoreAtom s n
  | .arr A B => .arr (restore s A) (restore s B)
  | .meet A B => .meet (restore s A) (restore s B)

/-- The direct decoder agrees with the former two-step decoder on every
    certificate tree, including trees outside the input grammar. -/
theorem restore_read (s : Rules.Sys) (a : Tree) : restore s (read a) = decode s a := by
  unfold Recognition.Curry.read decode
  induction a using Recognition.readPublic.induct <;>
    simp only [Recognition.readPublic,restore, *]

/-- The rule list is data. No test of an opaque alphabet predicate is run
    by the machine. -/
structure Presents (p : Nat → Prop) (L : Theory) : Prop where
  sound : ∀ (S : Meaning Ty), S.read = read → S.allowed = All p → Models S.interpret L
  complete : ∀ {M : Model}, Models M L → ∀ {A}, All p A → M (legal (rawCode A))

theorem all_present : Presents (fun _ => True) allTypes := by
  constructor
  · intro S _ e
    simp only [allTypes,models_cons,models_nil,and_true,Valid,Require]
    intro v
    change S.allowed (S.read (v 0))
    rw [e]
    generalize S.read (v 0) = a
    induction a <;> simp [All, *]
  · exact fun {_} h {_} _ => every_legal h _

def letters : List Nat → Theory
  | [] => []
  | i :: is => ⟨quote (legal (atom i)),[]⟩ :: letters is

theorem letters_iff (is : List Nat) :
    Models M (letters is) ↔ ∀ i ∈ is, M (legal (atom i)) := by
  induction is with
  | nil => simp [letters]
  | cons i is ih =>
    simp only [letters,models_cons,Valid,Require,eval_quote,ih,List.forall_mem_cons]
    exact ⟨fun h => ⟨h.1 (bind []),h.2⟩,fun h => ⟨fun _ => h.1,h.2⟩⟩

open Pat in
def alphabet (is : List Nat) : Theory :=
  let a := var 0
  let b := var 1
  letters is ++
    [⟨P.legal (P.arr a b), [P.legal a,P.legal b]⟩,
     ⟨P.legal (P.meet a b), [P.legal a,P.legal b]⟩]

theorem finite_present {is} (e : ∀ i, i ∈ is ↔ p i) : Presents p (alphabet is) := by
  constructor
  · intro S hr ha
    simp only [alphabet,models_append,letters_iff,models_cons,models_nil,and_true,Valid,Require]
    have l (a) : S.interpret (legal a) ↔ All p (read a) := by
      change S.allowed (S.read a) ↔ _
      rw [hr,ha]
    refine ⟨?_,?_,?_⟩
    · intro i h
      apply (l _).mpr
      change All p (read (rawCode (.atom i)))
      rw [read_raw]
      exact (e i).mp h
    · exact fun v a b => (l _).mpr ⟨(l (v 0)).mp a,(l (v 1)).mp b⟩
    · exact fun v a b => (l _).mpr ⟨(l (v 0)).mp a,(l (v 1)).mp b⟩
  · intro M h A
    simp only [alphabet,models_append,letters_iff,models_cons,models_nil,and_true,Valid,Require] at h
    induction A with
    | atom i => exact fun hi => h.1 i ((e i).mpr hi)
    | arr a b f g => exact fun d => h.2.1 (bind [rawCode a,rawCode b]) (f d.1) (g d.2)
    | meet a b f g => exact fun d => h.2.2 (bind [rawCode a,rawCode b]) (f d.1) (g d.2)

theorem single_present (i : Nat) : Presents (fun j => j = i) (alphabet [i]) :=
  finite_present (by simp)

theorem two_present : Presents TwoNames.Two (alphabet [0,1]) :=
  finite_present (by intro i; simp [TwoNames.Two]; omega)

def enlarged (s : Rules.Sys) := alphabet ((List.range 5).filter (fun i => decide (Extensions.letter s i)))

theorem enlarged_present (s : Rules.Sys) : Presents (Extensions.letter s) (enlarged s) := by
  apply finite_present
  intro i
  simp only [List.mem_filter,List.mem_range,decide_eq_true_eq,and_iff_right_iff_imp]
  unfold Extensions.letter
  omega

end FrontierResearch.Compiler
