import FrontierResearch.Compiler.Backend

namespace FrontierResearch.Compiler
open Computability
namespace Backend

def liveEvent (r x : Nat) : Option Bool :=
  if x = event r false then some false
  else if x = event r true then some true
  else none

def decode (xs : List Nat) : Regs := fun r => xs.filterMap (liveEvent r)
def Clean (p : Code) (xs : List Nat) := ∀ x ∈ xs, 0 < x ∧ x < symbols p

variable {p : Code} {r q e z o x : Nat} {xs ys : List Nat} {bit : Bool}

theorem live_event (i r v) : liveEvent i (event r v) = if i = r then some v else none := by
  cases i <;> cases r <;> cases v <;> simp [liveEvent,event,inputSymbol] <;>
    (repeat' split) <;> first | rfl | omega

theorem live_hole (r) : liveEvent r hole = none := by
  cases r <;> simp [liveEvent,event,hole,inputSymbol] <;> (repeat' split) <;> first | rfl | omega

theorem live_some (h : liveEvent r x = some bit) : x = event r bit := by
  unfold liveEvent at h
  split at h
  · cases h; assumption
  · split at h <;> cases h; assumption

theorem decode_push (r v xs) :
    decode (event r v :: xs) = put (decode xs) r (v :: decode xs r) := by
  funext i
  by_cases h : i = r <;> simp [decode,put,live_event,h]

theorem decode_input (w : Word) : decode (w.map inputSymbol) = init w := by
  induction w with
  | nil =>
    funext i
    simp [decode,init,put]
  | cons b w ih =>
    change decode (event 0 b :: w.map inputSymbol) = _
    rw [decode_push,ih]
    funext i
    by_cases e : i = 0 <;> simp [init,put,e]

theorem event_ok (h : r ≤ largest p) (v) : 0 < event r v ∧ event r v < symbols p := by
  cases v <;> simp [event,inputSymbol,symbols] <;> split <;> omega

theorem clean_input (p : Code) (w : Word) : Clean p (w.map inputSymbol) := by
  intro x h
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  exact event_ok (Nat.zero_le (largest p)) b

/-- Skip all events before the first live one for this register. -/
inductive Pop (r : Nat) : List Nat → Option Bool → List Nat → Prop where
  | miss : Pop r [] none []
  | hit {xs : List Nat} : Pop r (event r v :: xs) (some v) (hole :: xs)
  | skip {x : Nat} {xs ys : List Nat} : liveEvent r x = none → Pop r xs v ys → Pop r (x::xs) v (x::ys)

theorem pop_exists (r xs) : ∃ v ys, Pop r xs v ys := by
  induction xs with
  | nil => exact ⟨_,_,.miss⟩
  | cons x xs ih =>
    cases e : liveEvent r x with
    | none =>
      obtain ⟨_,_,h⟩ := ih
      exact ⟨_,_,.skip e h⟩
    | some v =>
      rw [live_some e]
      exact ⟨_,_,.hit⟩

theorem Pop.clean {v} (h : Pop r xs v ys) (g : Clean p xs) : Clean p ys := by
  induction h with
  | miss => exact g
  | hit =>
    simp only [Clean,List.forall_mem_cons] at g ⊢
    exact ⟨by unfold hole symbols; omega,g.2⟩
  | skip _ _ ih =>
    simp only [Clean,List.forall_mem_cons] at g ⊢
    exact ⟨g.1,ih g.2⟩

theorem Pop.same {v i} (h : Pop r xs v ys) (ne : i ≠ r) : decode ys i = decode xs i := by
  induction h with
  | miss => rfl
  | hit => simp [decode,live_hole,live_event,ne]
  | skip _ _ ih =>
    unfold decode at ih ⊢
    simp only [List.filterMap_cons,ih]

theorem Pop.top {v} (h : Pop r xs v ys) :
    decode xs r = v.toList ++ decode ys r ∧ (v = none → decode ys r = []) := by
  induction h with
  | miss => exact ⟨rfl,fun _ => rfl⟩
  | hit => simp [decode,live_hole,live_event]
  | skip e _ ih =>
    unfold decode at ih ⊢
    simpa [e] using ih

def branch (e z o : Nat) (v : Option Bool) :=
  match v with
  | none => e
  | some b => if b then o else z

theorem Pop.act {v} (h : Pop r xs v ys) (e z o) :
    Compiler.act (decode xs) (.pop r e z o) = some (branch e z o v, decode ys) := by
  rw [Compiler.act,h.top.1]
  cases v with
  | none =>
    have eq : xs = ys := by
      induction xs generalizing ys with
      | nil => cases h; rfl
      | cons x xs ih => cases h with | skip _ g => rw [ih g]
    rw [h.top.2 rfl,eq]
    rfl
  | some v =>
    have eq : put (decode xs) r (decode ys r) = decode ys := by
      funext i
      by_cases a : i = r
      · simp [put,a]
      · exact (if_neg a).trans (h.same a).symm
    exact congrArg (fun s => some (branch e z o (some v),s)) eq

end Backend

end FrontierResearch.Compiler
