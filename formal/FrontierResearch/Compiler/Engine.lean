import FrontierResearch.Compiler.Horn

namespace FrontierResearch.Compiler
open Computability

/-!  A deterministic bit-stack recognizer for finite Horn proofs.

The implementation is kept in this file so that the public interfaces in
`Horn.lean` and `Stacks.lean` remain deliberately small.  The first part of
the file records the word-level invariants used by the assembler below.
-/

abbrev Bits := Word

def treePrefix (w : Bits) : Option (Tree × Bits) :=
  Computability.parse w

def treeWord (w : Bits) : Prop := ∃ t, serialize t = w

theorem treePrefix_serialize (t : Tree) :
    treePrefix (serialize t) = some (t, []) := by
  exact Computability.parse_serialize t

theorem treeWord_serialize (t : Tree) : treeWord (serialize t) :=
  ⟨t, rfl⟩

/-! ## A small structured assembler

The command language below has only the four machine actions exposed by
`Instr`.  `done` returns to a continuation and `whilePop` is the one sharing
construct needed by the search.  The compiler duplicates finite branches and
uses absolute addresses, so the generated object is an ordinary finite
`Code`, not an interpreter or a partial program.
-/

inductive Cmd where
  | done
  | halt
  | push (r : Nat) (b : Bool) (next : Cmd)
  | pop (r : Nat) (empty onFalse onTrue : Cmd)
  | seq (first second : Cmd)
  | whilePop (r : Nat) (after onFalse onTrue : Cmd)
deriving Repr

def clen : Cmd → Nat
  | .done => 1
  | .halt => 1
  | .push _ _ next => 1 + clen next
  | .pop _ empty onFalse onTrue => 1 + clen empty + clen onFalse + clen onTrue
  | .seq first second => clen first + clen second
  | .whilePop _ after onFalse onTrue =>
      1 + clen after + clen onFalse + clen onTrue

def comp (base k : Nat) : Cmd → Code
  | .done => [.jump k]
  | .halt => [.halt]
  | .push r b next =>
      .push r b (base + 1) :: comp (base + 1) k next
  | .pop r empty onFalse onTrue =>
      let le := clen empty
      let lf := clen onFalse
      let lt := clen onTrue
      .pop r (base + 1) (base + 1 + le) (base + 1 + le + lf) ::
        (comp (base + 1) k empty ++
          comp (base + 1 + le) k onFalse ++
          comp (base + 1 + le + lf) k onTrue)
  | .seq first second =>
      comp base (base + clen first) first ++
        comp (base + clen first) k second
  | .whilePop r after onFalse onTrue =>
      let lf := clen onFalse
      let lt := clen onTrue
      .pop r (base + 1 + lf + lt) (base + 1) (base + 1 + lf) ::
        (comp (base + 1) base onFalse ++
          comp (base + 1 + lf) base onTrue ++
          comp (base + 1 + lf + lt) k after)

theorem comp_length (base k : Nat) (c : Cmd) :
    (comp base k c).length = clen c := by
  induction c generalizing base k with
  | done | halt => simp [comp, clen]
  | push r b next ih =>
      simp only [comp, clen, List.length_cons, List.length_append]
      rw [ih]
      omega
  | pop r empty onFalse onTrue ie iff it =>
      simp only [comp, clen, List.length_cons, List.length_append]
      rw [ie, iff, it]
      omega
  | seq first second ihFirst ihSecond =>
      simp only [comp, clen, List.length_append]
      rw [ihFirst, ihSecond]
  | whilePop r after onFalse onTrue ia iff it =>
      simp only [comp, clen, List.length_cons, List.length_append]
      rw [ia, iff, it]
      omega

def compileTop (c : Cmd) : Code := comp 0 (clen c) c ++ [.halt]

theorem compileTop_length (c : Cmd) : (compileTop c).length = clen c + 1 := by
  simp [compileTop, comp_length]

theorem clen_pos (c : Cmd) : 0 < clen c := by
  induction c <;> simp [clen] <;> omega

theorem fetch_prefix (pre block tail : Code) (base : Nat)
    (hp : pre.length = base) (hb : block ≠ []) :
    fetch (pre ++ block ++ tail) base = fetch (block ++ tail) 0 := by
  subst base
  cases block with
  | nil => exact False.elim (hb rfl)
  | cons a block => simp [List.append_assoc, fetch]

theorem comp_nonempty (base k : Nat) (c : Cmd) : comp base k c ≠ [] := by
  intro h
  have := comp_length base k c
  rw [h] at this
  exact Nat.not_lt_zero _ (this ▸ clen_pos c)

inductive COutcome where
  | returned
  | stopped
deriving DecidableEq, Repr

inductive CExec : Cmd → Regs → COutcome → Regs → Prop where
  | done (s : Regs) : CExec .done s .returned s
  | halt (s : Regs) : CExec .halt s .stopped s
  | push {r : Nat} {b : Bool} {next : Cmd} {s s' : Regs} {o : COutcome}
      (h : CExec next (put s r (b :: s r)) o s') :
      CExec (.push r b next) s o s'
  | popEmpty {r : Nat} {empty onFalse onTrue : Cmd} {s s' : Regs} {o : COutcome}
      (hs : s r = []) (h : CExec empty s o s') :
      CExec (.pop r empty onFalse onTrue) s o s'
  | popFalse {r : Nat} {empty onFalse onTrue : Cmd} {s s' : Regs} {w : Word}
      {o : COutcome} (hs : s r = false :: w)
      (h : CExec onFalse (put s r w) o s') :
      CExec (.pop r empty onFalse onTrue) s o s'
  | popTrue {r : Nat} {empty onFalse onTrue : Cmd} {s s' : Regs} {w : Word}
      {o : COutcome} (hs : s r = true :: w)
      (h : CExec onTrue (put s r w) o s') :
      CExec (.pop r empty onFalse onTrue) s o s'
  | seqStopped {first second : Cmd} {s s' : Regs}
      (h : CExec first s .stopped s') :
      CExec (.seq first second) s .stopped s'
  | seqReturned {first second : Cmd} {s s' s'' : Regs} {o : COutcome}
      (h₁ : CExec first s .returned s') (h₂ : CExec second s' o s'') :
      CExec (.seq first second) s o s''
  | whileEmpty {r : Nat} {after onFalse onTrue : Cmd} {s s' : Regs} {o : COutcome}
      (hs : s r = []) (h : CExec after s o s') :
      CExec (.whilePop r after onFalse onTrue) s o s'
  | whileFalseStopped {r : Nat} {after onFalse onTrue : Cmd}
      {s s' : Regs} {w : Word} (hs : s r = false :: w)
      (h : CExec onFalse (put s r w) .stopped s') :
      CExec (.whilePop r after onFalse onTrue) s .stopped s'
  | whileFalse {r : Nat} {after onFalse onTrue : Cmd} {s s' s'' : Regs}
      {w : Word} {o : COutcome} (hs : s r = false :: w)
      (h₁ : CExec onFalse (put s r w) .returned s')
      (h₂ : CExec (.whilePop r after onFalse onTrue) s' o s'') :
      CExec (.whilePop r after onFalse onTrue) s o s''
  | whileTrueStopped {r : Nat} {after onFalse onTrue : Cmd}
      {s s' : Regs} {w : Word} (hs : s r = true :: w)
      (h : CExec onTrue (put s r w) .stopped s') :
      CExec (.whilePop r after onFalse onTrue) s .stopped s'
  | whileTrue {r : Nat} {after onFalse onTrue : Cmd} {s s' s'' : Regs}
      {w : Word} {o : COutcome} (hs : s r = true :: w)
      (h₁ : CExec onTrue (put s r w) .returned s')
      (h₂ : CExec (.whilePop r after onFalse onTrue) s' o s'') :
      CExec (.whilePop r after onFalse onTrue) s o s''

/-! The raw machine's reflexive transitive closure. -/

inductive Reach (p : Code) : Nat → Regs → Nat → Regs → Prop where
  | refl {q : Nat} {s : Regs} : Reach p q s q s
  | step {q q' qf : Nat} {s s' sf : Regs}
      (ha : act s (fetch p q) = some (q', s'))
      (hr : Reach p q' s' qf sf) : Reach p q s qf sf

theorem Reach.trans {p : Code} {q₁ q₂ q₃ : Nat} {s₁ s₂ s₃ : Regs}
    (h₁ : Reach p q₁ s₁ q₂ s₂) (h₂ : Reach p q₂ s₂ q₃ s₃) :
    Reach p q₁ s₁ q₃ s₃ := by
  induction h₁ with
  | refl => exact h₂
  | step ha hr ih => exact .step ha (ih h₂)

theorem stops_iff_reach_halt (p : Code) (q : Nat) (s : Regs) :
    Stops p q s ↔ ∃ q' s', Reach p q s q' s' ∧ fetch p q' = .halt := by
  constructor
  · intro h
    induction h with
    | done hhalt => exact ⟨_, _, .refl, hhalt⟩
    | @step q s q' s' ha hs ih =>
        rcases ih with ⟨qf, sf, hr, hh⟩
        exact ⟨qf, sf, .step ha hr, hh⟩
  · rintro ⟨q', s', hr, hh⟩
    induction hr with
    | refl => exact .done hh
    | @step q s q' s' qf sf ha hr ih => exact .step ha (ih hh)

theorem Reach.to_stops {p : Code} {q q' : Nat} {s s' : Regs}
    (hr : Reach p q s q' s') (hs : Stops p q' s') : Stops p q s := by
  induction hr with
  | refl => exact hs
  | step ha hr ih => exact .step ha (ih hs)

def CTrace (p : Code) (base k : Nat) (s s' : Regs) :
    COutcome → Prop
  | .returned => Reach p base s k s'
  | .stopped => Stops p base s

theorem cexec_trace
    (pre : Code) (base k : Nat) (tail : Code) (c : Cmd)
    (hp : pre.length = base) {s s' : Regs} {o : COutcome}
    (h : CExec c s o s') :
    CTrace (pre ++ comp base k c ++ tail) base k s s' o := by
  induction h generalizing pre base k tail with
  | done s =>
      have hf := fetch_prefix pre (comp base k .done) tail base hp
        (comp_nonempty base k .done)
      have hstep : act s (fetch (pre ++ comp base k .done ++ tail) base) =
          some (k, s) := by
        rw [hf]
        simp [comp, fetch, act]
      exact .step hstep .refl
  | @push r b next s s' o h ih =>
      have hf := fetch_prefix pre (comp base k (.push r b next)) tail base hp
        (comp_nonempty base k (.push r b next))
      have hstep : act s (fetch (pre ++ comp base k (.push r b next) ++ tail) base) =
          some (base + 1, put s r (b :: s r)) := by
        rw [hf]
        simp [comp, fetch, act]
      have hp' : (pre ++ [Instr.push r b (base + 1)]).length = base + 1 := by
        simp [hp]
      have hr := ih (pre := pre ++ [Instr.push r b (base + 1)])
        (base := base + 1) (k := k) (tail := tail) hp'
      cases o with
      | returned =>
          have hrest : Reach
              (pre ++ [Instr.push r b (base + 1)] ++ comp (base + 1) k next ++ tail)
              (base + 1) (put s r (b :: s r)) k s' := by
            simpa [CTrace] using hr
          have hstep' : act s
              (fetch (pre ++ [Instr.push r b (base + 1)] ++
                comp (base + 1) k next ++ tail) base) =
              some (base + 1, put s r (b :: s r)) := by
            simpa [comp, List.append_assoc] using hstep
          have hreach := Reach.step hstep' hrest
          simpa [comp, List.append_assoc, CTrace] using hreach
      | stopped =>
          have hstep' : act s
              (fetch (pre ++ [Instr.push r b (base + 1)] ++
                comp (base + 1) k next ++ tail) base) =
              some (base + 1, put s r (b :: s r)) := by
            simpa [comp, List.append_assoc] using hstep
          have hstop : Stops
              (pre ++ [Instr.push r b (base + 1)] ++ comp (base + 1) k next ++ tail)
              (base + 1) (put s r (b :: s r)) := by
            simpa [comp, List.append_assoc, CTrace] using hr
          simpa [comp, List.append_assoc, CTrace] using
            Reach.to_stops (Reach.step hstep' .refl) hstop
  | halt s =>
      have hf := fetch_prefix pre (comp base k .halt) tail base hp
        (comp_nonempty base k .halt)
      simpa [comp, fetch, CTrace] using (Stops.done (by
        simpa [comp, fetch] using hf :
          fetch (pre ++ comp base k .halt ++ tail) base = .halt))
  | @popEmpty r empty onFalse onTrue s s' o hs h ih =>
      let le := clen empty
      let lf := clen onFalse
      have hp' : (pre ++ [Instr.pop r (base + 1) (base + 1 + le)
          (base + 1 + le + lf)]).length = base + 1 := by
        simp [hp]
      have hf := fetch_prefix pre (comp base k (.pop r empty onFalse onTrue)) tail base hp
        (comp_nonempty base k (.pop r empty onFalse onTrue))
      have hstep : act s
          (fetch (pre ++ comp base k (.pop r empty onFalse onTrue) ++ tail) base) =
          some (base + 1, s) := by
        rw [hf]
        simp [comp, fetch, act, hs, le, lf]
      have hr := ih (pre := pre ++
          [Instr.pop r (base + 1) (base + 1 + le) (base + 1 + le + lf)])
        (base := base + 1) (k := k)
        (tail := comp (base + 1 + le) k onFalse ++
          comp (base + 1 + le + clen onFalse) k onTrue ++ tail) hp'
      cases o with
      | returned =>
          have hrest : Reach
              (pre ++ [Instr.pop r (base + 1) (base + 1 + le)
                (base + 1 + le + lf)] ++ comp (base + 1) k empty ++
                comp (base + 1 + le) k onFalse ++
                comp (base + 1 + le + clen onFalse) k onTrue ++ tail)
              (base + 1) s k s' := by
            simpa [CTrace] using hr
          have hstep' : act s
              (fetch (pre ++ [Instr.pop r (base + 1) (base + 1 + le)
                (base + 1 + le + lf)] ++ comp (base + 1) k empty ++
                comp (base + 1 + le) k onFalse ++
                comp (base + 1 + le + clen onFalse) k onTrue ++ tail) base) =
              some (base + 1, s) := by
            simpa [comp, List.append_assoc] using hstep
          simpa [comp, List.append_assoc, CTrace] using
            Reach.step hstep' hrest
      | stopped =>
          have hstop : Stops
              (pre ++ [Instr.pop r (base + 1) (base + 1 + le)
                (base + 1 + le + lf)] ++ comp (base + 1) k empty ++
                comp (base + 1 + le) k onFalse ++
                comp (base + 1 + le + clen onFalse) k onTrue ++ tail)
              (base + 1) s := by
            simpa [CTrace] using hr
          have hstep' : act s
              (fetch (pre ++ [Instr.pop r (base + 1) (base + 1 + le)
                (base + 1 + le + lf)] ++ comp (base + 1) k empty ++
                comp (base + 1 + le) k onFalse ++
                comp (base + 1 + le + clen onFalse) k onTrue ++ tail) base) =
              some (base + 1, s) := by
            simpa [comp, List.append_assoc] using hstep
          simpa [comp, List.append_assoc, CTrace] using
            Reach.to_stops (Reach.step hstep' .refl) hstop
  | @popFalse r empty onFalse onTrue s s' w o hs h ih =>
      let le := clen empty
      let lf := clen onFalse
      have hp' : (pre ++ [Instr.pop r (base + 1) (base + 1 + le)
          (base + 1 + le + lf)] ++ comp (base + 1) k empty).length =
          base + 1 + le := by
        simp [hp, comp_length, le]
        omega
      have hf := fetch_prefix pre (comp base k (.pop r empty onFalse onTrue)) tail base hp
        (comp_nonempty base k (.pop r empty onFalse onTrue))
      have hstep : act s
          (fetch (pre ++ comp base k (.pop r empty onFalse onTrue) ++ tail) base) =
          some (base + 1 + le, put s r w) := by
        rw [hf]
        simp [comp, fetch, act, hs, le, lf]
      have hr := ih (pre := pre ++
          [Instr.pop r (base + 1) (base + 1 + le) (base + 1 + le + lf)] ++
          comp (base + 1) k empty)
        (base := base + 1 + le) (k := k)
        (tail := comp (base + 1 + le + lf) k onTrue ++ tail) hp'
      cases o with
      | returned =>
          have hrest : Reach
              (pre ++ [Instr.pop r (base + 1) (base + 1 + le)
                (base + 1 + le + lf)] ++ comp (base + 1) k empty ++
                comp (base + 1 + le) k onFalse ++
                comp (base + 1 + le + clen onFalse) k onTrue ++ tail)
              (base + 1 + le) (put s r w) k s' := by
            simpa [CTrace] using hr
          have hstep' : act s
              (fetch (pre ++ [Instr.pop r (base + 1) (base + 1 + le)
                (base + 1 + le + lf)] ++ comp (base + 1) k empty ++
                comp (base + 1 + le) k onFalse ++
                comp (base + 1 + le + clen onFalse) k onTrue ++ tail) base) =
              some (base + 1 + le, put s r w) := by
            simpa [comp, List.append_assoc, le] using hstep
          simpa [comp, List.append_assoc, CTrace] using
            Reach.step hstep' hrest
      | stopped =>
          have hstop : Stops
              (pre ++ [Instr.pop r (base + 1) (base + 1 + le)
                (base + 1 + le + lf)] ++ comp (base + 1) k empty ++
                comp (base + 1 + le) k onFalse ++
                comp (base + 1 + le + clen onFalse) k onTrue ++ tail)
              (base + 1 + le) (put s r w) := by
            simpa [CTrace] using hr
          have hstep' : act s
              (fetch (pre ++ [Instr.pop r (base + 1) (base + 1 + le)
                (base + 1 + le + lf)] ++ comp (base + 1) k empty ++
                comp (base + 1 + le) k onFalse ++
                comp (base + 1 + le + clen onFalse) k onTrue ++ tail) base) =
              some (base + 1 + le, put s r w) := by
            simpa [comp, List.append_assoc, le] using hstep
          simpa [comp, List.append_assoc, CTrace] using
            Reach.to_stops (Reach.step hstep' .refl) hstop
  | @popTrue r empty onFalse onTrue s s' w o hs h ih =>
      let le := clen empty
      let lf := clen onFalse
      have hp' : (pre ++ [Instr.pop r (base + 1) (base + 1 + le)
          (base + 1 + le + lf)] ++ comp (base + 1) k empty ++
          comp (base + 1 + le) k onFalse).length = base + 1 + le + lf := by
        simp [hp, comp_length, le, lf]
        omega
      have hf := fetch_prefix pre (comp base k (.pop r empty onFalse onTrue)) tail base hp
        (comp_nonempty base k (.pop r empty onFalse onTrue))
      have hstep : act s
          (fetch (pre ++ comp base k (.pop r empty onFalse onTrue) ++ tail) base) =
          some (base + 1 + le + lf, put s r w) := by
        rw [hf]
        simp [comp, fetch, act, hs, le, lf]
      have hr := ih (pre := pre ++
          [Instr.pop r (base + 1) (base + 1 + le) (base + 1 + le + lf)] ++
          comp (base + 1) k empty ++ comp (base + 1 + le) k onFalse)
        (base := base + 1 + le + lf) (k := k)
        (tail := tail) hp'
      cases o with
      | returned =>
          have hrest : Reach
              (pre ++ [Instr.pop r (base + 1) (base + 1 + le)
                (base + 1 + le + lf)] ++ comp (base + 1) k empty ++
                comp (base + 1 + le) k onFalse ++
                comp (base + 1 + le + clen onFalse) k onTrue ++ tail)
              (base + 1 + le + lf) (put s r w) k s' := by
            simpa [CTrace] using hr
          have hstep' : act s
              (fetch (pre ++ [Instr.pop r (base + 1) (base + 1 + le)
                (base + 1 + le + lf)] ++ comp (base + 1) k empty ++
                comp (base + 1 + le) k onFalse ++
                comp (base + 1 + le + clen onFalse) k onTrue ++ tail) base) =
              some (base + 1 + le + lf, put s r w) := by
            simpa [comp, List.append_assoc, le, lf] using hstep
          simpa [comp, List.append_assoc, CTrace] using
            Reach.step hstep' hrest
      | stopped =>
          have hstop : Stops
              (pre ++ [Instr.pop r (base + 1) (base + 1 + le)
                (base + 1 + le + lf)] ++ comp (base + 1) k empty ++
                comp (base + 1 + le) k onFalse ++
                comp (base + 1 + le + clen onFalse) k onTrue ++ tail)
              (base + 1 + le + lf) (put s r w) := by
            simpa [CTrace] using hr
          have hstep' : act s
              (fetch (pre ++ [Instr.pop r (base + 1) (base + 1 + le)
                (base + 1 + le + lf)] ++ comp (base + 1) k empty ++
                comp (base + 1 + le) k onFalse ++
                comp (base + 1 + le + clen onFalse) k onTrue ++ tail) base) =
              some (base + 1 + le + lf, put s r w) := by
            simpa [comp, List.append_assoc, le, lf] using hstep
          simpa [comp, List.append_assoc, CTrace] using
            Reach.to_stops (Reach.step hstep' .refl) hstop
  | seqStopped h ih =>
      simpa [comp, List.append_assoc, CTrace] using
        (ih (pre := pre) (base := base) (k := base + clen _)
          (tail := comp (base + clen _) k _ ++ tail) hp)
  | @seqReturned first second s s' s'' o h₁ h₂ ih₁ ih₂ =>
      let b₂ := base + clen first
      have hp₂ : (pre ++ comp base b₂ first).length = b₂ := by
        simp [hp, comp_length, b₂]
      have hfirst := ih₁ (pre := pre) (base := base) (k := b₂)
        (tail := comp b₂ k second ++ tail) hp
      have hsecond := ih₂ (pre := pre ++ comp base b₂ first)
        (base := b₂) (k := k) (tail := tail) hp₂
      cases o with
      | returned =>
          have hr₁ : Reach
              (pre ++ comp base b₂ first ++ comp b₂ k second ++ tail)
              base s b₂ s' := by
            simpa [CTrace] using hfirst
          have hr₂ : Reach
              (pre ++ comp base b₂ first ++ comp b₂ k second ++ tail)
              b₂ s' k s'' := by
            simpa [CTrace, List.append_assoc] using hsecond
          simpa [comp, List.append_assoc, CTrace] using hr₁.trans hr₂
      | stopped =>
          have hr₁ : Reach
              (pre ++ comp base b₂ first ++ comp b₂ k second ++ tail)
              base s b₂ s' := by
            simpa [CTrace] using hfirst
          have hs₂ : Stops
              (pre ++ comp base b₂ first ++ comp b₂ k second ++ tail)
              b₂ s' := by
            simpa [CTrace, List.append_assoc] using hsecond
          simpa [comp, List.append_assoc, CTrace] using
            hr₁.to_stops hs₂
  | @whileEmpty r after onFalse onTrue s s' o hs h ih =>
      let lf := clen onFalse
      let lt := clen onTrue
      let ba := base + 1 + lf + lt
      have hp' : (pre ++ [Instr.pop r ba (base + 1) (base + 1 + lf)] ++
          comp (base + 1) base onFalse ++ comp (base + 1 + lf) base onTrue).length = ba := by
        simp [hp, comp_length, ba, lf, lt]
        omega
      have hf := fetch_prefix pre (comp base k
          (.whilePop r after onFalse onTrue)) tail base hp
        (comp_nonempty base k (.whilePop r after onFalse onTrue))
      have hstep : act s
          (fetch (pre ++ comp base k (.whilePop r after onFalse onTrue) ++ tail) base) =
          some (ba, s) := by
        rw [hf]
        simp [comp, fetch, act, hs, ba, lf, lt]
      have hr := ih (pre := pre ++ [Instr.pop r ba (base + 1) (base + 1 + lf)] ++
          comp (base + 1) base onFalse ++ comp (base + 1 + lf) base onTrue)
        (base := ba) (k := k) (tail := tail) hp'
      cases o with
      | returned =>
          have hrest : Reach
              (pre ++ [Instr.pop r ba (base + 1) (base + 1 + lf)] ++
                comp (base + 1) base onFalse ++ comp (base + 1 + lf) base onTrue ++
                comp ba k after ++ tail)
              ba s k s' := by
            simpa [CTrace] using hr
          have hstep' : act s
              (fetch (pre ++ [Instr.pop r ba (base + 1) (base + 1 + lf)] ++
                comp (base + 1) base onFalse ++ comp (base + 1 + lf) base onTrue ++
                comp ba k after ++ tail) base) = some (ba, s) := by
            simpa [comp, List.append_assoc, ba, lf, lt] using hstep
          simpa [comp, List.append_assoc, CTrace, ba, lf, lt] using
            Reach.step hstep' hrest
      | stopped =>
          have hstop : Stops
              (pre ++ [Instr.pop r ba (base + 1) (base + 1 + lf)] ++
                comp (base + 1) base onFalse ++ comp (base + 1 + lf) base onTrue ++
                comp ba k after ++ tail) ba s := by
            simpa [CTrace] using hr
          have hstep' : act s
              (fetch (pre ++ [Instr.pop r ba (base + 1) (base + 1 + lf)] ++
                comp (base + 1) base onFalse ++ comp (base + 1 + lf) base onTrue ++
                comp ba k after ++ tail) base) = some (ba, s) := by
            simpa [comp, List.append_assoc, ba, lf, lt] using hstep
          simpa [comp, List.append_assoc, CTrace, ba, lf, lt] using
            Reach.to_stops (Reach.step hstep' .refl) hstop
  | @whileFalseStopped r after onFalse onTrue s s' w hs h ih =>
      let lf := clen onFalse
      let lt := clen onTrue
      let ba := base + 1 + lf + lt
      let bf := base + 1
      have hp' : (pre ++ [Instr.pop r ba bf (base + 1 + lf)]).length = bf := by
        simp [hp, bf]
      have hf := fetch_prefix pre (comp base k
          (.whilePop r after onFalse onTrue)) tail base hp
        (comp_nonempty base k (.whilePop r after onFalse onTrue))
      have hstep : act s
          (fetch (pre ++ comp base k (.whilePop r after onFalse onTrue) ++ tail) base) =
          some (bf, put s r w) := by
        rw [hf]
        simp [comp, fetch, act, hs, bf, ba, lf, lt]
      have hr := ih (pre := pre ++ [Instr.pop r ba bf (base + 1 + lf)])
        (base := bf) (k := base)
        (tail := comp (base + 1 + lf) base onTrue ++ comp ba k after ++ tail) hp'
      have hstop : Stops
          (pre ++ [Instr.pop r ba bf (base + 1 + lf)] ++
            comp bf base onFalse ++ comp (base + 1 + lf) base onTrue ++
            comp ba k after ++ tail) bf (put s r w) := by
        simpa [CTrace] using hr
      have hstep' : act s
          (fetch (pre ++ [Instr.pop r ba bf (base + 1 + lf)] ++
            comp bf base onFalse ++ comp (base + 1 + lf) base onTrue ++
            comp ba k after ++ tail) base) = some (bf, put s r w) := by
        simpa [comp, List.append_assoc, bf, ba, lf, lt] using hstep
      simpa [comp, List.append_assoc, CTrace, bf, ba, lf, lt] using
        Reach.to_stops (Reach.step hstep' .refl) hstop
  | @whileFalse r after onFalse onTrue s s' s'' w o hs h₁ h₂ ih₁ ih₂ =>
      let lf := clen onFalse
      let lt := clen onTrue
      let ba := base + 1 + lf + lt
      let bf := base + 1
      have hp₁ : (pre ++ [Instr.pop r ba bf (base + 1 + lf)]).length = bf := by
        simp [hp, bf]
      have hf := fetch_prefix pre (comp base k
          (.whilePop r after onFalse onTrue)) tail base hp
        (comp_nonempty base k (.whilePop r after onFalse onTrue))
      have hstep : act s
          (fetch (pre ++ comp base k (.whilePop r after onFalse onTrue) ++ tail) base) =
          some (bf, put s r w) := by
        rw [hf]
        simp [comp, fetch, act, hs, bf, ba, lf, lt]
      have hbody := ih₁ (pre := pre ++ [Instr.pop r ba bf (base + 1 + lf)])
        (base := bf) (k := base)
        (tail := comp (base + 1 + lf) base onTrue ++ comp ba k after ++ tail) hp₁
      have hrec := ih₂ (pre := pre) (base := base) (k := k) (tail := tail) hp
      cases o with
      | returned =>
          have hrbody : Reach
              (pre ++ [Instr.pop r ba bf (base + 1 + lf)] ++
                comp bf base onFalse ++ comp (base + 1 + lf) base onTrue ++
                comp ba k after ++ tail)
              bf (put s r w) base s' := by
            simpa [CTrace] using hbody
          have hrrec : Reach
              (pre ++ comp base k (.whilePop r after onFalse onTrue) ++ tail)
              base s' k s'' := by
            simpa [CTrace] using hrec
          have hbody' : Reach
              (pre ++ [Instr.pop r ba bf (base + 1 + lf)] ++
                comp bf base onFalse ++ comp (base + 1 + lf) base onTrue ++
                comp ba k after ++ tail)
              bf (put s r w) base s' := hrbody
          have hstep' : act s
              (fetch (pre ++ [Instr.pop r ba bf (base + 1 + lf)] ++
                comp bf base onFalse ++ comp (base + 1 + lf) base onTrue ++
                comp ba k after ++ tail) base) = some (bf, put s r w) := by
            simpa [comp, List.append_assoc, bf, ba, lf, lt] using hstep
          have hrec' : Reach
              (pre ++ [Instr.pop r ba bf (base + 1 + lf)] ++
                comp bf base onFalse ++ comp (base + 1 + lf) base onTrue ++
                comp ba k after ++ tail)
              base s' k s'' := by
            simpa [comp, List.append_assoc] using hrrec
          simpa [comp, List.append_assoc, CTrace] using
            (Reach.step hstep' hbody').trans hrec'
      | stopped =>
          have hrbody : Reach
              (pre ++ [Instr.pop r ba bf (base + 1 + lf)] ++
                comp bf base onFalse ++ comp (base + 1 + lf) base onTrue ++
                comp ba k after ++ tail)
              bf (put s r w) base s' := by
            simpa [CTrace] using hbody
          have hsrec : Stops
              (pre ++ comp base k (.whilePop r after onFalse onTrue) ++ tail)
              base s' := by
            simpa [CTrace] using hrec
          have hstep' : act s
              (fetch (pre ++ [Instr.pop r ba bf (base + 1 + lf)] ++
                comp bf base onFalse ++ comp (base + 1 + lf) base onTrue ++
                comp ba k after ++ tail) base) = some (bf, put s r w) := by
            simpa [comp, List.append_assoc, bf, ba, lf, lt] using hstep
          have hsrec' : Stops
              (pre ++ [Instr.pop r ba bf (base + 1 + lf)] ++
                comp bf base onFalse ++ comp (base + 1 + lf) base onTrue ++
                comp ba k after ++ tail) base s' := by
            simpa [comp, List.append_assoc] using hsrec
          simpa [comp, List.append_assoc, CTrace] using
            Reach.to_stops (Reach.step hstep' .refl) (hrbody.to_stops hsrec')

  | @whileTrueStopped r after onFalse onTrue s s' w hs h ih =>
      let lf := clen onFalse
      let lt := clen onTrue
      let ba := base + 1 + lf + lt
      let bt := base + 1 + lf
      have hp' : (pre ++ [Instr.pop r ba (base + 1) bt] ++
          comp (base + 1) base onFalse).length = bt := by
        simp [hp, comp_length, bt, lf]
        omega
      have hf := fetch_prefix pre (comp base k
          (.whilePop r after onFalse onTrue)) tail base hp
        (comp_nonempty base k (.whilePop r after onFalse onTrue))
      have hstep : act s
          (fetch (pre ++ comp base k (.whilePop r after onFalse onTrue) ++ tail) base) =
          some (bt, put s r w) := by
        rw [hf]
        simp [comp, fetch, act, hs, bt, ba, lf, lt]
      have hr := ih (pre := pre ++ [Instr.pop r ba (base + 1) bt] ++
          comp (base + 1) base onFalse)
        (base := bt) (k := base)
        (tail := comp ba k after ++ tail) hp'
      have hstop : Stops
          (pre ++ [Instr.pop r ba (base + 1) bt] ++
            comp (base + 1) base onFalse ++ comp bt base onTrue ++
            comp ba k after ++ tail) bt (put s r w) := by
        simpa [CTrace] using hr
      have hstep' : act s
          (fetch (pre ++ [Instr.pop r ba (base + 1) bt] ++
            comp (base + 1) base onFalse ++ comp bt base onTrue ++
            comp ba k after ++ tail) base) = some (bt, put s r w) := by
        simpa [comp, List.append_assoc, bt, ba, lf, lt] using hstep
      simpa [comp, List.append_assoc, CTrace, bt, ba, lf, lt] using
        Reach.to_stops (Reach.step hstep' .refl) hstop
  | @whileTrue r after onFalse onTrue s s' s'' w o hs h₁ h₂ ih₁ ih₂ =>
      let lf := clen onFalse
      let lt := clen onTrue
      let ba := base + 1 + lf + lt
      let bt := base + 1 + lf
      have hp₁ : (pre ++ [Instr.pop r ba (base + 1) bt] ++
          comp (base + 1) base onFalse).length = bt := by
        simp [hp, comp_length, bt, lf]
        omega
      have hf := fetch_prefix pre (comp base k
          (.whilePop r after onFalse onTrue)) tail base hp
        (comp_nonempty base k (.whilePop r after onFalse onTrue))
      have hstep : act s
          (fetch (pre ++ comp base k (.whilePop r after onFalse onTrue) ++ tail) base) =
          some (bt, put s r w) := by
        rw [hf]
        simp [comp, fetch, act, hs, bt, ba, lf, lt]
      have hbody := ih₁ (pre := pre ++ [Instr.pop r ba (base + 1) bt] ++
          comp (base + 1) base onFalse)
        (base := bt) (k := base)
        (tail := comp ba k after ++ tail) hp₁
      have hrec := ih₂ (pre := pre) (base := base) (k := k) (tail := tail) hp
      cases o with
      | returned =>
          have hrbody : Reach
              (pre ++ [Instr.pop r ba (base + 1) bt] ++
                comp (base + 1) base onFalse ++ comp bt base onTrue ++
                comp ba k after ++ tail)
              bt (put s r w) base s' := by
            simpa [CTrace] using hbody
          have hrrec : Reach
              (pre ++ comp base k (.whilePop r after onFalse onTrue) ++ tail)
              base s' k s'' := by
            simpa [CTrace] using hrec
          have hstep' : act s
              (fetch (pre ++ [Instr.pop r ba (base + 1) bt] ++
                comp (base + 1) base onFalse ++ comp bt base onTrue ++
                comp ba k after ++ tail) base) = some (bt, put s r w) := by
            simpa [comp, List.append_assoc, bt, ba, lf, lt] using hstep
          have hrec' : Reach
              (pre ++ [Instr.pop r ba (base + 1) bt] ++
                comp (base + 1) base onFalse ++ comp bt base onTrue ++
                comp ba k after ++ tail)
              base s' k s'' := by
            simpa [comp, List.append_assoc] using hrrec
          simpa [comp, List.append_assoc, CTrace] using
            (Reach.step hstep' hrbody).trans hrec'
      | stopped =>
          have hrbody : Reach
              (pre ++ [Instr.pop r ba (base + 1) bt] ++
                comp (base + 1) base onFalse ++ comp bt base onTrue ++
                comp ba k after ++ tail)
              bt (put s r w) base s' := by
            simpa [CTrace] using hbody
          have hsrec : Stops
              (pre ++ comp base k (.whilePop r after onFalse onTrue) ++ tail)
              base s' := by
            simpa [CTrace] using hrec
          have hstep' : act s
              (fetch (pre ++ [Instr.pop r ba (base + 1) bt] ++
                comp (base + 1) base onFalse ++ comp bt base onTrue ++
                comp ba k after ++ tail) base) = some (bt, put s r w) := by
            simpa [comp, List.append_assoc, bt, ba, lf, lt] using hstep
          have hsrec' : Stops
              (pre ++ [Instr.pop r ba (base + 1) bt] ++
                comp (base + 1) base onFalse ++ comp bt base onTrue ++
                comp ba k after ++ tail) base s' := by
            simpa [comp, List.append_assoc] using hsrec
          simpa [comp, List.append_assoc, CTrace] using
            Reach.to_stops (Reach.step hstep' .refl) (hrbody.to_stops hsrec')

theorem cexec_returned_reach
    (pre : Code) (base k : Nat) (tail : Code) (c : Cmd)
    (hp : pre.length = base) {s s' : Regs}
    (h : CExec c s .returned s') :
    Reach (pre ++ comp base k c ++ tail) base s k s' := by
  simpa [CTrace] using (cexec_trace pre base k tail c hp h)

theorem cexec_stopped_stops
    (pre : Code) (base k : Nat) (tail : Code) (c : Cmd)
    (hp : pre.length = base) {s s' : Regs}
    (h : CExec c s .stopped s') :
    Stops (pre ++ comp base k c ++ tail) base s := by
  simpa [CTrace] using (cexec_trace pre base k tail c hp h)

end FrontierResearch.Compiler
