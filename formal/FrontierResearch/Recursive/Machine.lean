import FrontierResearch.Recursive.Syntax

namespace FrontierResearch.Recursive.Machine
open Rules (Tm)

/-- Free levels stay fixed when reading under another abstraction. -/
inductive Code where
  | free (level : Nat)
  | app (f x : Code)
  | funC (body : Tm) (env : Nat → Code)

abbrev Env := Nat → Code
def push (x : Code) (ρ : Env) : Env
  | 0 => x
  | i+1 => ρ i

def pack (ρ : Env) : Tm → Code
  | .var i => ρ i
  | .lam m => .funC m ρ
  | .app m n => .app (pack ρ m) (pack ρ n)

inductive Step : Code → Code → Prop where
  | beta : Step (.app (.funC m ρ) x) (pack (push x ρ) m)
  | op : Step f g → Step (.app f x) (.app g x)

theorem uniqueStep {c d e} (h : Step c d) (k : Step c e) : d = e := by
  induction h generalizing e with
  | beta => cases k with
    | beta => rfl
    | op h => cases h
  | op h ih => cases k with
    | beta => cases h
    | op k => rw [ih k]

inductive Neu : Code → Prop where
  | free : Neu (.free i)
  | app : Neu f → Neu (.app f x)

theorem stuck {c d} (n : Neu c) (h : Step c d) : False := by
  induction n generalizing d with
  | free => cases h
  | app n ih => cases h with
    | beta => cases n
    | op k => exact ih k

/-- Partial deterministic readback. Its variable clause is used at levels i < k.
    A D derivation, rather than readback alone, certifies the output's scope. -/
inductive Read : Nat → Code → Tm → Prop where
  | free : i < k → Read k (.free i) (.var (k - (i+1)))
  | app : Neu f → Read k f m → Read k x n → Read k (.app f x) (.app m n)
  | lam : Read (k+1) (pack (push (.free k) ρ) m) n → Read k (.funC m ρ) (.lam n)
  | step : Step c d → Read k d m → Read k c m

theorem read_after {k c d m} (s : Step c d) (r : Read k c m) : Read k d m := by
  cases r with
  | step t u => rw [uniqueStep s t]; exact u
  | app n _ _ => exact False.elim (stuck (.app n) s)
  | free | lam => cases s

theorem deterministic {k c m n} (r : Read k c m) (t : Read k c n) : m = n := by
  induction r generalizing n with
  | free => cases t with
    | free => rfl
    | step h _ => cases h
  | app a _ _ ih jh => cases t with
    | app _ r s => rw [ih r, jh s]
    | step h _ => exact False.elim (stuck (.app a) h)
  | lam _ ih => cases t with
    | lam h => rw [ih h]
    | step h _ => cases h
  | step h _ ih => exact ih (read_after h t)

inductive ReachesFunction : Code → Prop where
  | done : ReachesFunction (.funC m ρ)
  | step : Step c d → ReachesFunction d → ReachesFunction c

theorem read_function {k f n} (h : ReachesFunction f)
    (r : Read (k+1) (.app f (.free k)) n) : Read k f (.lam n) := by
  induction h with
  | done => exact .lam (read_after .beta r)
  | step s _ ih => exact .step s (ih (read_after (.op s) r))

end FrontierResearch.Recursive.Machine
