import FrontierResearch.Compiler.Scan

namespace FrontierResearch.Compiler
open Computability
namespace Backend

variable {p : Code} {j q : Nat} {xs : List Nat} {b : Bool}

theorem largest_ge {i} (h : i ∈ p) : register i ≤ largest p := by
  induction h with
  | head => exact Nat.le_max_left ..
  | tail _ _ ih => exact Nat.le_trans ih (Nat.le_max_right ..)

theorem fetched {i} (hf : fetch p q = i) : i ∈ p ∨ i = .jump q := by
  unfold fetch at hf
  cases e : p[q]? with
  | none => rw [e] at hf; exact .inr hf.symm
  | some a =>
    rw [e] at hf
    cases hf
    exact .inl (List.mem_of_getElem? e)

theorem target_mem {i} (h : i ∈ p) (m : j ∈ targets i) : j ∈ pcs p :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,h,m⟩)

theorem scan_mem {r e z o} (h : Instr.pop r e z o ∈ p) :
    Phase.scan r e z o ∈ (device p).states := by
  have a : Phase.scan r e z o ∈ p.flatMap searches :=
    List.mem_flatMap.mpr ⟨_,h,List.mem_cons_self ..⟩
  simp [device,states,a]

theorem start (p : Code) (w : Word) :
    Leads (machine p) (initialConfiguration (machine p) w)
      (home p 0 (w.map inputSymbol)) := by
  have mem : Phase.init ∈ (device p).states := List.mem_cons_self ..
  have eq : 0 = (device p).pc (some Phase.init) := (device p).start_pc.symm
  unfold initialConfiguration
  rw [eq]
  cases w with
  | nil =>
    exact (device p).tick (t := ⟨[],0,[]⟩) (r := some (.ctl 0)) (y := 0) (dir := .stay)
      mem (zero_ok p) rfl
  | cons bit w =>
    have h := (event_ok (Nat.zero_le (largest p)) bit).2
    have a : (device p).δ .init (inputSymbol bit) = keep (.ctl 0) (inputSymbol bit) .left :=
      by cases bit <;> rfl
    exact (device p).tick (t := ⟨[],inputSymbol bit,w.map inputSymbol⟩) mem h a

theorem halt (hq : q ∈ pcs p) (h : fetch p q = .halt) :
    Runs (machine p) (home p q xs) .accept := by
  have e : (device p).δ (.ctl q) 0 = (none,0,Move.stay) := by simp [device,action,h]
  exact ((device p).tick (t := ⟨[],0,xs⟩) (pc_mem hq) (zero_ok p) e).accepts (.accept rfl)

/-- The only representation slack is a possible trailing blank. -/
def Represents (p : Code) (q : Nat) (s : Regs) (a : Configuration) :=
  q ∈ pcs p ∧ ∃ xs b, Clean p xs ∧ s = decode xs ∧ a = home p q (xs ++ pad b)

theorem simulate {s a} (h : Represents p q s a) (live : fetch p q ≠ .halt) :
    ∃ j t c, act s (fetch p q) = some (j,t) ∧ Leads (machine p) a c ∧ Represents p j t c := by
  obtain ⟨hq,xs,b,g,rfl,rfl⟩ := h
  have pc := pc_mem hq
  let atHome := fun (t : Option Phase × Nat × Move) (e : (device p).δ (.ctl q) 0 = t) =>
    (device p).tick (t := ⟨[],0,xs ++ pad b⟩) (r := t.1) (y := t.2.1) (dir := t.2.2)
      pc (zero_ok p) e
  cases f : fetch p q with
  | halt => contradiction
  | jump j =>
    have dst : j ∈ pcs p := by
      rcases fetched f with m | a
      · exact target_mem m (List.mem_cons_self ..)
      · cases a; exact hq
    have k := atHome (keep (.ctl j) 0 .stay) (by simp [device,action,f])
    exact ⟨j,decode xs,_,rfl,k,dst,xs,b,g,rfl,rfl⟩
  | push r v j =>
    have m := (fetched f).resolve_right (by simp)
    have dst : j ∈ pcs p := target_mem m (List.mem_cons_self ..)
    have k := atHome (keep (.ctl j) (event r v) .left) (by simp [device,action,f])
    have ok := event_ok (r := r) (largest_ge m) v
    exact ⟨j,_,_,rfl,k,dst,event r v :: xs,b,List.forall_mem_cons.mpr ⟨ok,g⟩,
      (decode_push ..).symm,rfl⟩
  | pop r e z o =>
    have m := (fetched f).resolve_right (by simp)
    obtain ⟨v,ys,u⟩ := pop_exists r xs
    have dst : branch e z o v ∈ pcs p := by
      apply target_mem m
      cases v with
      | none => simp [branch,targets]
      | some b => cases b <;> simp [branch,targets]
    have k := atHome (keep (.scan r e z o) 0 .right) (by simp [device,action,f])
    have l := scan (b := b) (ls := []) u g (by simp [Clean]) (scan_mem m) dst
    have eq : applyMove 0 .right ⟨[],0,xs ++ pad b⟩ = rightOf [] (xs ++ pad b) := by
      cases xs ++ pad b <;> rfl
    rw [← eq] at l
    exact ⟨_,_,_,u.act e z o,k.trans l,dst,ys,b || v.isNone,u.clean g,rfl,rfl⟩

theorem preserves {s a} (h : Represents p q s a) (d : Stops p q s) :
    Runs (machine p) a .accept := by
  induction d generalizing a with
  | done f =>
    obtain ⟨hq,_,_,_,_,rfl⟩ := h
    exact halt hq f
  | @step q _ _ _ e _ ih =>
    have live : fetch p q ≠ .halt := by
      intro eq
      rw [eq] at e
      cases e
    obtain ⟨_,_,_,f,k,r⟩ := simulate h live
    rw [e] at f
    cases f
    exact k.accepts (ih r)

theorem reflects {s a n} (h : Represents p q s a) (d : Time (machine p) a n) :
    Stops p q s := by
  induction n using Nat.strongRecOn generalizing q s a with
  | ind n ih =>
    by_cases f : fetch p q = .halt
    · exact .done f
    obtain ⟨_,_,_,actEq,lead,rep⟩ := simulate h f
    obtain ⟨m,lt,t⟩ := lead.decreases d
    exact .step actEq (ih m lt rep t)

end Backend

theorem machine_iff (p : Code) (w : Word) :
    accepts (machine p) w ↔ acceptsCode p w := by
  have h : Backend.Represents p 0 (init w) (Backend.home p 0 (w.map inputSymbol)) :=
    ⟨List.mem_cons_self ..,w.map inputSymbol,false,Backend.clean_input p w,
      (Backend.decode_input w).symm,by simp [Backend.pad]⟩
  constructor
  · intro d
    obtain ⟨_,u⟩ := timed d
    obtain ⟨_,_,k⟩ := (Backend.start p w).decreases u
    exact Backend.reflects h k
  · exact fun d => (Backend.start p w).accepts (Backend.preserves h d)

end FrontierResearch.Compiler
