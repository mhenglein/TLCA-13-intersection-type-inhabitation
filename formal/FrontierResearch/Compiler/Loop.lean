import FrontierResearch.Compiler.Enumerate

namespace FrontierResearch.Compiler
open Computability
open Verification

/-- A single finite loop. A failed trial leaves the original input in 0,
    advances register 1 and resets every other register before returning. -/
def engine (L : Theory) : Code := .jump 1 :: comp 1 0 (.seq (trial L) advance)

namespace Verification


/-- Count actual instructions when reasoning backwards. A cycle of
    failed trials cannot explain a finite accepting execution. -/
inductive Ends (p : Code) : Nat → Nat → Regs → Prop where
  | done : fetch p q = .halt → Ends p 0 q s
  | step : act s (fetch p q) = some (q',t) → Ends p n q' t → Ends p (n+1) q s

variable {p : Code} {L : Theory} {q q' : Nat} {s t : Regs} {x : Tree} {w : Word}

theorem counted (h : Stops p q s) : ∃ n, Ends p n q s := by
  induction h with
  | done d => exact ⟨_,.done d⟩
  | step e _ ih =>
    obtain ⟨_,k⟩ := ih
    exact ⟨_,.step e k⟩

theorem forward {n} (a : Reach p q s q' t) (h : Ends p n q s) :
    ∃ m, m ≤ n ∧ Ends p m q' t := by
  induction a generalizing n with
  | refl => exact ⟨_,Nat.le_refl _,h⟩
  | step e _ ih =>
    cases h with
    | done d => rw [d] at e; cases e
    | step f g =>
      rw [e] at f
      cases f
      obtain ⟨m,l,r⟩ := ih g
      exact ⟨m,Nat.le_succ_of_le l,r⟩

theorem trace {o} (d : CExec (.seq (trial L) advance) s o t) :
    CTrace (engine L) 1 0 s t o := by
  have h := cexec_trace [.jump 1] 1 0 [] _ rfl d
  rw [List.append_nil] at h
  exact h

theorem accept (h : Run (trial L) (store (serialize x) w) (verdict (serialize x) w true)) :
    Stops (engine L) 0 (store (serialize x) w) :=
  .step (q' := 1) (s' := store (serialize x) w) rfl
    (trace (t := verdict (serialize x) w true) (o := .stopped)
      (.seqReturned h (.popEmpty rfl (.halt _))))

theorem retry (h : Run (trial L) (store (serialize x) w) (verdict (serialize x) w false)) :
    Reach (engine L) 1 (store (serialize x) w) 0 (store (serialize x) (next w)) :=
  trace (o := .returned) (.seqReturned h (failed ..))

theorem engine_sound {n} (h : Ends (engine L) n 0 (store (serialize x) w)) : Prov L x := by
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    obtain ⟨ok,d,m⟩ := trial_total L x w
    cases ok with
    | true => exact m rfl
    | false =>
      cases h with
      | done e => cases e
      | step e t =>
        cases e
        obtain ⟨j,l,k⟩ := forward (retry d) t
        exact ih j (Nat.lt_succ_of_le l) k

theorem engine_complete (d : Prov L x) : Stops (engine L) 0 (store (serialize x) []) := by
  obtain ⟨w,h⟩ := trial_complete d
  obtain ⟨n,rfl⟩ := exhaustive w
  have a := accept h
  suffices ∀ j, Stops (engine L) 0 (store (serialize x) (nth j)) →
      Stops (engine L) 0 (store (serialize x) []) from this n a
  intro j
  induction j with
  | zero => exact fun t => t
  | succ j ih =>
    intro t
    apply ih
    obtain ⟨ok,r,_⟩ := trial_total L x (nth j)
    cases ok
    · exact .step rfl ((retry r).to_stops t)
    · exact accept r

theorem store_init (u : Word) : store u [] = init u := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

end Verification

theorem engine_iff (L : Theory) (x : Tree) :
    acceptsCode (engine L) (serialize x) ↔ Prov L x := by
  unfold acceptsCode
  rw [← store_init]
  exact ⟨fun h => (counted h).elim (fun _ e => engine_sound e),engine_complete⟩

end FrontierResearch.Compiler
