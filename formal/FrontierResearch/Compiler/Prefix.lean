import FrontierResearch.Compiler.Stacks

namespace FrontierResearch.Compiler
namespace Prefix

def raisePC : Instr → Instr
  | .halt => .halt
  | .jump q => .jump (q+1)
  | .push r b q => .push r b (q+1)
  | .pop r e z o => .pop r (e+1) (z+1) (o+1)

def insert (p : Code) (b : Bool) : Code := .push 0 b 1 :: p.map raisePC

theorem shifted (p : Code) (b q) :
    fetch (insert p b) (q+1) = raisePC (fetch p q) := by
  simp only [fetch,insert,List.getElem?_cons_succ,List.getElem?_map]
  cases p[q]? <;> rfl

theorem raised (s : Regs) (i : Instr) :
    act s (raisePC i) = (act s i).map (fun x => (x.1+1,x.2)) := by
  cases i with
  | pop r e z o =>
    simp only [act,raisePC]
    cases s r with
    | nil => rfl
    | cons b w => cases b <;> rfl
  | _ => rfl

theorem shift_iff (p : Code) (b q s) : Stops (insert p b) (q+1) s ↔ Stops p q s := by
  constructor
  · intro h
    generalize eq : q+1 = pc at h
    induction h generalizing q with
    | done e =>
      rw [← eq,shifted] at e
      apply Stops.done
      cases i : fetch p q <;> simp_all [raisePC]
    | step e _ ih =>
      rw [← eq,shifted,raised] at e
      obtain ⟨⟨n,t⟩,actEq,h⟩ := Option.map_eq_some_iff.mp e
      cases h
      exact .step actEq (ih n rfl)
  · intro h
    induction h with
    | done e => exact .done (by rw [shifted,e]; rfl)
    | step e _ ih => exact .step (by rw [shifted,raised,e]; rfl) ih

theorem single (p : Code) (b w) :
    acceptsCode (insert p b) w ↔ acceptsCode p (b :: w) := by
  have eq : act (init w) (fetch (insert p b) 0) = some (1,init (b :: w)) := by
    change some (1,put (init w) 0 (b :: w)) = _
    have f : put (init w) 0 (b :: w) = init (b :: w) := by
      funext i
      by_cases e : i = 0 <;> simp [put,init,e]
    rw [f]
  constructor
  · intro h
    cases h with
    | done e => cases e
    | step e t =>
      rw [eq] at e
      cases e
      exact (shift_iff p b 0 _).mp t
  · exact fun h => .step eq ((shift_iff p b 0 _).mpr h)

end Prefix

/-- Prefixes are supplied by a finite run of pushes in reverse order.
    This also specializes a joint machine to any fixed finite header. -/
def prepend (p : Code) : Word → Code
  | [] => p
  | b :: bs => prepend (Prefix.insert p b) bs

theorem prepend_iff (p : Code) (u w : Word) :
    acceptsCode (prepend p u) w ↔ acceptsCode p (u ++ w) := by
  induction u generalizing p with
  | nil => rfl
  | cons b bs ih => exact (ih _).trans (Prefix.single p b (bs ++ w))

end FrontierResearch.Compiler
