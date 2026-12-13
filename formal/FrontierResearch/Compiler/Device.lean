import FrontierResearch.Compiler.Stacks

namespace FrontierResearch.Compiler
open Computability

/-- A finite table written with named states. The initial state is listed
    first. The absent target is acceptance. Undeclared targets get a stuck
    code, distinct from both halts. -/
structure Device (α : Type) where
  start : α
  states : List α
  symbols : Nat
  δ : α → Nat → Option α × Nat × Move

namespace Device
variable {α : Type} [DecidableEq α] (D : Device α)

def names := D.start :: D.states

def pc : Option α → Nat
  | none => D.names.length + 1
  | some q => D.names.idxOf q

def row (q : α) (x : Nat) : Transition :=
  let t := D.δ q x
  ⟨D.pc (some q),x,t.2.1,D.pc t.1,t.2.2⟩

def rows : List Transition :=
  D.names.flatMap fun q => (List.range D.symbols).map (D.row q)

def writes : List Transition → Nat
  | [] => 0
  | t :: ts => max t.write (writes ts)

def machine : TapeMachine :=
  ⟨D.names.length+3, max D.symbols (writes D.rows) + 1,0,
    D.pc none,D.names.length+2,D.rows⟩

@[simp] theorem start_pc : D.pc (some D.start) = 0 := List.idxOf_cons_self

theorem pc_le (q : α) : D.pc (some q) ≤ D.names.length := List.idxOf_le_length

theorem live (q : α) :
    D.pc (some q) ≠ D.machine.accept ∧ D.pc (some q) ≠ D.machine.reject :=
  ⟨Nat.ne_of_lt (Nat.lt_succ_of_le (D.pc_le q)),
   Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_le (D.pc_le q)))⟩

theorem pc_bound (q) : D.pc q < D.machine.stateCount := by
  cases q with
  | none => exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
  | some q => exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_le (D.pc_le q)))

theorem read_back {q : α} (h : q ∈ D.names) : D.names[D.pc (some q)]? = some q := by
  have l := List.idxOf_lt_length_iff.mpr h
  rw [pc,List.getElem?_eq_getElem l,List.getElem_idxOf l]

theorem mem_rows (t : Transition) :
    t ∈ D.machine.transitions ↔ ∃ q ∈ D.names, ∃ x < D.symbols, D.row q x = t := by
  simp [machine,rows]

theorem deterministic : Deterministic D.machine := by
  intro t u a b
  obtain ⟨q,hq,x,_,rfl⟩ := (D.mem_rows t).mp a
  obtain ⟨r,hr,y,_,rfl⟩ := (D.mem_rows u).mp b
  change D.pc (some q) = D.pc (some r) → x = y → _
  intro e f
  have eq := D.read_back hq
  rw [e,D.read_back hr] at eq
  cases eq
  cases f
  rfl

theorem write_bound {ts : List Transition} {t} (h : t ∈ ts) : t.write ≤ writes ts := by
  induction h with
  | head => exact Nat.le_max_left ..
  | tail _ _ ih => exact Nat.le_trans ih (Nat.le_max_right ..)

theorem ok : WellFormed D.machine ∧ Deterministic D.machine ∧
    D.machine.reject ≠ D.machine.accept := by
  refine ⟨⟨Nat.zero_lt_succ _,D.pc_bound none,Nat.lt_succ_self _,?_⟩,
    D.deterministic,Nat.succ_ne_self _⟩
  intro t h
  have w : t.write ≤ writes D.rows := write_bound h
  obtain ⟨q,_,x,hx,rfl⟩ := (D.mem_rows t).mp h
  exact ⟨D.pc_bound (some q),Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hx) (Nat.le_max_left ..)),
    Nat.lt_succ_of_le (Nat.le_trans w (Nat.le_max_right ..)),D.pc_bound (D.δ q x).1⟩

theorem lookup {q x} (hq : q ∈ D.states) (hx : x < D.symbols) :
    Computability.lookup D.machine (D.pc (some q)) x = some (D.row q x) := by
  have mem := (D.mem_rows _).mpr ⟨q,List.mem_cons_of_mem _ hq,x,hx,rfl⟩
  unfold Computability.lookup
  cases e : List.find? _ _ with
  | none =>
    have bad := List.find?_eq_none.mp e _ mem
    exact False.elim (bad (by simp [row]))
  | some t =>
    have h := List.find?_some e
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rw [D.deterministic (List.mem_of_find?_eq_some e) mem h.1 h.2]

end Device

end FrontierResearch.Compiler
