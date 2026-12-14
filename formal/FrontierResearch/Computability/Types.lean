import FrontierResearch.Computability.RawCode
import FrontierResearch.Computability.FiniteTypes
import FrontierResearch.Family.Applications

/-! FiniteTypes proves the common translation. Here we change the two
    atom codes for ordinary and recursive Curry typing. -/

namespace FrontierResearch.Computability
open Tree Family Family.Closure

theorem raw_render (A : Rules.Ty .HL) :
    render (atom 0) (atom 1) A = rawCode (TwoNames.write A) := by
  induction A with
  | top h => cases h
  | _ => simp_all [render,rawCode,TwoNames.write,TwoNames.a,TwoNames.b]

theorem one_render (i : Nat) (A : Rules.Ty .HL) :
    render (rawCode (OneAtom.encode i TwoNames.a)) (rawCode (OneAtom.encode i TwoNames.b)) A =
      rawCode (OneAtom.encode i (TwoNames.write A)) := by
  induction A with
  | top h => cases h
  | w | phi => rfl
  | arr _ _ h k | meet _ _ h k => simp only [render,TwoNames.write,OneAtom.encode,rawCode,h,k]

theorem raw_run (A : NatDyad) :
    Eval (typeProg (atom 0) (atom 1)) (dyCode A) (rawCode (TwoNames.target A.closed)) := by
  rw [TwoNames.target,← raw_render]
  exact compiled hl _ _ _

def oneProg (i : Nat) :=
  typeProg (rawCode (OneAtom.encode i TwoNames.a)) (rawCode (OneAtom.encode i TwoNames.b))

theorem one_run (i : Nat) (A : NatDyad) :
    Eval (oneProg i) (dyCode A) (rawCode (TwoNames.one i A.closed)) := by
  rw [TwoNames.one,TwoNames.target,← one_render]
  exact compiled hl _ _ _

end FrontierResearch.Computability
