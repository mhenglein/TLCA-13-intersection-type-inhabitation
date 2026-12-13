import FrontierResearch.Computability.Programs
import FrontierResearch.Family.Applications

namespace FrontierResearch.Computability
open Tree Family.Closure

/- A decider has to give a Boolean answer on every actual input.
   We impose no condition on malformed codes. -/
def Decides {α : Type} (code : α → Tree) (P : α → Prop) (p : Prog) :=
  ∀ x, (Eval p (code x) boolYes ∧ P x) ∨ (Eval p (code x) boolNo ∧ ¬ P x)

def Hard {α : Type} (code : α → Tree) (P : α → Prop) :=
  ∀ p, ¬ Decides code P p

theorem diagonal : Hard id D := diagonal_not_decidable

theorem Hard.transfer {α β : Type} {a : α → Tree} {b : β → Tree}
    {P : α → Prop} {Q : β → Prop} (h : Hard a P) (f : α → β) (q : Prog)
    (runs : ∀ x, Eval q (a x) (b (f x))) (correct : ∀ x, P x ↔ Q (f x)) :
    Hard b Q := by
  intro p dec
  apply h (compose p q)
  intro x
  rcases dec (f x) with ⟨e,t⟩|⟨e,t⟩
  · exact .inl ⟨.compose (runs x) e,(correct x).mpr t⟩
  · exact .inr ⟨.compose (runs x) e,t ∘ (correct x).mp⟩

def dyCode : NatDyad → Tree
  | .rel i j => node leaf (node (numeral i) (numeral j))
  | .imp a b => node (numeral 1) (node (dyCode a) (dyCode b))
  | .all a => node (numeral 2) (dyCode a)

theorem dy_inj : Function.Injective dyCode := by
  intro a
  induction a with
  | rel i j =>
    intro b e
    cases b <;> simp [dyCode,numeral] at e
    rw [numeral_injective e.1,numeral_injective e.2]
  | imp a b ia ib =>
    intro c e
    cases c <;> simp [dyCode,numeral] at e
    rw [ia e.1,ib e.2]
  | all a ia =>
    intro c e
    cases c <;> simp [dyCode,numeral] at e
    rw [ia e]

variable {p q : Prog} {x a b c d y : Tree}

def left (p : Prog) := compose first p
def right (p : Prog) := compose second p
def inc (p : Prog) := pair (const leaf) p

theorem Eval.l (h : Eval p x (node a b)) : Eval (left p) x a := .compose h (.first ..)
theorem Eval.r (h : Eval p x (node a b)) : Eval (right p) x b := .compose h (.second ..)
theorem Eval.up (h : Eval p x a) : Eval (inc p) x (node leaf a) := .pair (.const ..) h

/- The step gets its own code as the first component. Each recursive
   call uses universal evaluation. Only terminating calls can be used. -/
def start (p : Prog) := compose p (pair (const p) ident)
def again (arg : Prog) := compose universal (pair first (pair first arg))

theorem Eval.start (h : Eval p (node p x) y) : Eval (Computability.start p) x y :=
  .compose (.pair (.const ..) (.ident _)) h

theorem Eval.call (arg : Eval q (node p x) a) (h : Eval p (node p a) y) :
    Eval (again q) (node p x) y :=
  .compose (.pair (.first ..) (.pair (.first ..) arg)) (.universal h)

def maximum : Prog :=
  let a := left second
  let b := right second
  ifLeaf a b (ifLeaf b a (inc (again (pair (right a) (right b)))))

theorem max_run (i j : Nat) :
    Eval maximum (node maximum (node (numeral i) (numeral j))) (numeral (max i j)) := by
  induction i generalizing j with
  | zero =>
    rw [Nat.zero_max]
    exact .ifLeaf_yes (Eval.second ..).l (Eval.second ..).r
  | succ i ih =>
    cases j with
    | zero =>
      rw [Nat.max_zero]
      exact .ifLeaf_no (Eval.second ..).l (.ifLeaf_yes (Eval.second ..).r (Eval.second ..).l)
    | succ j =>
      rw [Nat.succ_max_succ]
      exact .ifLeaf_no (Eval.second ..).l (.ifLeaf_no (Eval.second ..).r
        ((Eval.pair (Eval.second ..).l.r (Eval.second ..).r.r).call (ih j)).up)

end FrontierResearch.Computability
