import FrontierResearch.Compiler.Horn

namespace FrontierResearch.Compiler

/-- A structured assembler with an explicit return target. In a loop each
    nonempty branch returns to the test, which pops one more bit. -/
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
  induction c generalizing base k <;> simp [comp,clen, *] <;> omega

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

theorem Reach.to_stops {p : Code} {q q' : Nat} {s s' : Regs}
    (hr : Reach p q s q' s') (hs : Stops p q' s') : Stops p q s := by
  induction hr with
  | refl => exact hs
  | step ha hr ih => exact .step ha (ih hs)

def CTrace (p : Code) (base k : Nat) (s s' : Regs) :
    COutcome → Prop
  | .returned => Reach p base s k s'
  | .stopped => Stops p base s

/-- Location of a contiguous block in the complete program. -/
def Located (p : Code) (b : Nat) (block : Code) :=
  ∃ l r : Code, l.length = b ∧ p = l ++ block ++ r

variable {p u v : Code} {b k j : Nat} {s t w : Regs} {o : COutcome} {i : Instr}

theorem Located.first (h : Located p b (i :: u)) : fetch p b = i := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  simp [fetch,List.append_assoc]

theorem Located.rest (h : Located p b (i :: u)) : Located p (b+1) u := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  exact ⟨l ++ [i],r,by simp,by simp⟩

theorem Located.left (h : Located p b (u ++ v)) : Located p b u := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  exact ⟨l,v ++ r,rfl,by simp⟩

theorem Located.right (h : Located p b (u ++ v)) : Located p (b+u.length) v := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  exact ⟨l ++ u,r,by simp,by simp⟩

theorem Located.after {c} (h : Located p b (comp b k c ++ v)) :
    Located p (b+clen c) v := by
  rw [← comp_length b k c]
  exact h.right

theorem CTrace.thenDo (a : CTrace p b j s t .returned) (d : CTrace p j k t w o) :
    CTrace p b k s w o := by
  cases o
  · exact Reach.trans a d
  · exact Reach.to_stops a d

theorem CTrace.before (d : CTrace p j k t w o) (e : act s (fetch p b) = some (j,t)) :
    CTrace p b k s w o := by
  cases o
  · exact Reach.step e d
  · exact Stops.step e d

theorem assembler {c} (h : CExec c s o t) (loc : Located p b (comp b k c)) :
    CTrace p b k s t o := by
  induction h generalizing b k with
  | done =>
    simp only [comp] at loc
    exact Reach.step (by rw [loc.first]; rfl) .refl
  | halt =>
    simp only [comp] at loc
    exact Stops.done loc.first
  | push _ ih =>
    simp only [comp] at loc
    exact (ih loc.rest).before (by rw [loc.first]; rfl)
  | seqStopped _ ih =>
    simp only [comp] at loc
    have stop := ih loc.left
    exact stop
  | seqReturned _ _ ih iz =>
    simp only [comp] at loc
    exact (ih loc.left).thenDo (iz loc.after)
  | popEmpty hs _ ih =>
    simp only [comp] at loc
    exact (ih loc.rest.left.left).before (by rw [loc.first,act,hs] <;> rfl)
  | popFalse hs _ ih =>
    simp only [comp] at loc
    exact (ih loc.rest.left.after).before (by rw [loc.first,act,hs] <;> rfl)
  | popTrue hs _ ih | whileEmpty hs _ ih =>
    simp only [comp] at loc
    have l := loc.rest.right
    rw [List.length_append,comp_length,comp_length,← Nat.add_assoc] at l
    exact (ih l).before (by rw [loc.first,act,hs] <;> rfl)
  | whileFalseStopped hs _ ih =>
    simp only [comp] at loc
    exact Stops.step (by rw [loc.first,act,hs] <;> rfl) (ih loc.rest.left.left)
  | whileTrueStopped hs _ ih =>
    simp only [comp] at loc
    exact Stops.step (by rw [loc.first,act,hs] <;> rfl) (ih loc.rest.left.after)
  | whileFalse hs _ _ ih iz =>
    have loop := iz loc
    simp only [comp] at loc
    exact ((ih loc.rest.left.left).thenDo loop).before (by rw [loc.first,act,hs] <;> rfl)
  | whileTrue hs _ _ ih iz =>
    have loop := iz loc
    simp only [comp] at loc
    exact ((ih loc.rest.left.after).thenDo loop).before (by rw [loc.first,act,hs] <;> rfl)

theorem cexec_trace (pre : Code) (base k : Nat) (tail : Code) (c : Cmd)
    (hp : pre.length = base) {s s' : Regs} {o : COutcome} (h : CExec c s o s') :
    CTrace (pre ++ comp base k c ++ tail) base k s s' o :=
  assembler h ⟨pre,tail,hp,rfl⟩

end FrontierResearch.Compiler
