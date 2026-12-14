import FrontierResearch.Compiler.Indexed
import FrontierResearch.Compiler.Loop
import FrontierResearch.Compiler.Prefix
import FrontierResearch.Compiler.Simulate

namespace FrontierResearch.Compiler
open Computability
variable {s : Rules.Sys}

/-- Compile a joint query (header, type) or specialize the same proof
    rules to a fixed header. The input word is never preprocessed off tape. -/
def joint (L : Theory) := machine (prepend (engine L) [true,false])
def fixed (L : Theory) (k : Tree) :=
  machine (prepend (engine L) (true :: false :: true :: serialize k))

def ValidMachine (m : TapeMachine) := WellFormed m ∧ Deterministic m ∧ m.reject ≠ m.accept

theorem joint_ok (L) : ValidMachine (joint L) := machine_ok _
theorem fixed_ok (L k) : ValidMachine (fixed L k) := machine_ok _

theorem joint_iff (L k a) :
    accepts (joint L) (serialize (.node k a)) ↔ Prov L (goal k a) := by
  rw [joint,machine_iff,prepend_iff]
  exact engine_iff L (goal k a)

theorem fixed_iff (L k a) :
    accepts (fixed L k) (serialize a) ↔ Prov L (goal k a) := by
  rw [fixed,machine_iff,prepend_iff]
  exact engine_iff L (goal k a)

def compile (s : Rules.Sys) (mode : Recognition.Mode) := fixed (indexed s mode) .leaf

theorem compile_ok (s mode) : ValidMachine (compile s mode) := fixed_ok _ _

theorem compile_iff (mode) (a : Rules.Ty s) :
    accepts (compile s mode) (serialize (tyCode a)) ↔ ∃ m, Recognition.search mode a = some m :=
  (fixed_iff ..).trans (indexed_iff mode a)

theorem compile_full (a : Rules.Ty s) :
    accepts (compile s .full) (serialize (tyCode a)) ↔ Rules.Inhab a :=
  (compile_iff ..).trans (Recognition.search_iff a)

theorem compile_bare (a : Rules.Ty s) :
    accepts (compile s .bare) (serialize (tyCode a)) ↔ Family.Plain a :=
  (compile_iff ..).trans (Recognition.bare_search_iff a)

def Positive {α : Type} (code : α → Tree) (P : α → Prop) :=
  ∃ m : TapeMachine, ValidMachine m ∧ ∀ x, accepts m (serialize (code x)) ↔ P x

theorem all_positive (s : Rules.Sys) :
    Positive (tyCode (s := s)) Rules.Inhab ∧ Positive (tyCode (s := s)) Family.Plain :=
  ⟨⟨_,compile_ok _ .full,compile_full⟩,⟨_,compile_ok _ .bare,compile_bare⟩⟩

/-- In six-rule mode even the finite table is independent of the system.
    The theorem compares machines, without identifying the input languages. -/
theorem bare_machine (s t : Rules.Sys) : compile s .bare = compile t .bare := rfl

/-- Equal public codes preserve every closed six-rule subject, even
    across signatures. The compiled bare rule list ignores the index. -/
theorem bare_subject {t : Rules.Sys} {A : Rules.Ty s} {B : Rules.Ty t}
    (h : tyCode A = tyCode B) (m : Rules.Tm) :
    (Rules.Scoped 0 m ∧ Family.Bare [] m A) ↔ (Rules.Scoped 0 m ∧ Family.Bare [] m B) := by
  change (Rules.Scoped 0 m ∧ Recognition.Typing .bare [] m A) ↔
    (Rules.Scoped 0 m ∧ Recognition.Typing .bare [] m B)
  rw [← Recognition.attempts_iff, ← Recognition.attempts_iff,
      ← indexed_candidate, ← indexed_candidate, h]
  rfl

end FrontierResearch.Compiler
