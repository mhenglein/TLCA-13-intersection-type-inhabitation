import FrontierResearch.Compiler.Device

namespace FrontierResearch.Compiler
open Computability

/-- A finite accepting run with its exact transition count. -/
inductive Time (m : TapeMachine) : Configuration → Nat → Prop where
  | halt : c.state = m.accept → Time m c 0
  | step : c.state ≠ m.accept → c.state ≠ m.reject →
    lookup m c.state c.tape.head = some r →
    Time m ⟨r.next,applyMove m.blank r.move { c.tape with head := r.write }⟩ n →
    Time m c (n+1)

theorem timed {m c} (h : Runs m c .accept) : ∃ n, Time m c n := by
  generalize e : Outcome.accept = o at h
  induction h with
  | accept a => exact ⟨_,.halt a⟩
  | reject _ => contradiction
  | step a b l v _ ih =>
    obtain ⟨n,t⟩ := ih e
    rw [v] at t
    exact ⟨_,.step a b l t⟩

/-- A nonempty simulation fragment. Forward construction of a run and
    strict decrease of the remaining time use the same table lookup. -/
structure Leads (m : TapeMachine) (a b : Configuration) : Prop where
  accepts : Runs m b .accept → Runs m a .accept
  decreases : ∀ {n}, Time m a n → ∃ k, k < n ∧ Time m b k

theorem Leads.trans {m a b c} (f : Leads m a b) (g : Leads m b c) : Leads m a c := by
  refine ⟨fun e => f.accepts (g.accepts e),?_⟩
  intro n h
  obtain ⟨j,l,u⟩ := f.decreases h
  obtain ⟨k,r,t⟩ := g.decreases u
  exact ⟨k,Nat.lt_trans r l,t⟩

namespace Device
variable {α : Type} [DecidableEq α] (D : Device α)

def cfg (q : Option α) (t : Tape) : Configuration := ⟨D.pc q,t⟩

theorem tick {q : α} {t : Tape} {r y dir}
    (hq : q ∈ D.states) (hx : t.head < D.symbols)
    (e : D.δ q t.head = (r,y,dir)) :
    Leads D.machine (D.cfg (some q) t) (D.cfg r (applyMove 0 dir {t with head := y})) := by
  have l := D.lookup hq hx
  rw [row,e] at l
  have live := D.live q
  constructor
  · exact fun h => .step live.1 live.2 l rfl h
  · intro n h
    cases h with
    | halt z => exact False.elim (live.1 z)
    | step _ _ g d =>
      rw [show (D.cfg (some q) t).state = D.pc (some q) from rfl,
        show (D.cfg (some q) t).tape = t from rfl,l] at g
      cases g
      exact ⟨_,Nat.lt_succ_self _,d⟩

end Device

end FrontierResearch.Compiler
