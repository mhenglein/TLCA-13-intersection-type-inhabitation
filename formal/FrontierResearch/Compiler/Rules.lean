import FrontierResearch.Compiler.Horn
import FrontierResearch.Recognition.Typing
import FrontierResearch.Computability.Codes

namespace FrontierResearch.Compiler
open Computability
open Recognition (index termTree readTerm)

abbrev Model := Tree → Prop

/-- A Horn clause as a curried implication. -/
def Require (M : Model) (v : Nat → Tree) (Q : Prop) : List Pat → Prop
  | [] => Q
  | p :: ps => M (p.eval v) → Require M v Q ps

def Valid (M : Model) (r : Clause) :=
  ∀ v, Require M v (M (r.head.eval v)) r.pre

def Models (M : Model) (L : Theory) := ∀ r ∈ L, Valid M r

theorem require_iff (M v Q ps) :
    Require M v Q ps ↔ ((∀ p ∈ ps, M (p.eval v)) → Q) := by
  induction ps with
  | nil => simp [Require]
  | cons p ps ih => simp [Require,ih,and_imp]

theorem Prov.sound {M L} (h : Models M L) {x} (d : Prov L x) : M x := by
  induction d with
  | step r v hr _ ih => exact (require_iff ..).mp (h r hr v) ih

theorem Prov.model (L : Theory) : Models (Prov L) L := by
  intro r hr v
  exact (require_iff ..).mpr (Prov.step r v hr)

variable {M : Model} {L K : Theory} {r : Clause}

theorem models_cons : Models M (r :: L) ↔ Valid M r ∧ Models M L :=
  List.forall_mem_cons

@[simp] theorem models_nil : Models M [] := by simp [Models]

theorem models_append : Models M (L ++ K) ↔ Models M L ∧ Models M K := by
  exact List.forall_mem_append

/-- A conditional rule group. Its guard is checked at compile time. -/
def whenTrue (P : Prop) [Decidable P] (L : Theory) := if P then L else []

theorem models_when {P : Prop} [Decidable P] :
    Models M (whenTrue P L) ↔ (P → Models M L) := by
  unfold whenTrue
  split <;> simp_all

def quote : Tree → Pat
  | .leaf => .leaf
  | .node l r => .node (quote l) (quote r)

@[simp] theorem eval_quote (v t) : (quote t).eval v = t := by
  induction t <;> simp [quote, Pat.eval, *]

def bind : List Tree → Nat → Tree
  | [], _ => .leaf
  | t :: _, 0 => t
  | _ :: ts, i+1 => bind ts i

def fst : Tree → Tree
  | .leaf => .leaf
  | .node x _ => x

def snd : Tree → Tree
  | .leaf => .leaf
  | .node _ y => y

def ctx {α} (read : Tree → α) : Tree → List α
  | .leaf => []
  | .node x y => read x :: ctx read y

def pack {α} (code : α → Tree) : List α → Tree
  | [] => .leaf
  | x :: xs => .node (code x) (pack code xs)

def tag (i : Nat) (a : Tree) : Tree := .node (numeral i) a
def goal (k a : Tree) := tag 0 (.node k a)
def atSlot (g i a : Tree) := tag 1 (.node g (.node i a))
def scope (g m : Tree) := tag 2 (.node g m)
def typing (k g m a : Tree) := tag 3 (.node k (.node g (.node m a)))
def legal (a : Tree) := tag 4 a
def below (a b : Tree) := tag 5 (.node a b)
def convert (k a b : Tree) := tag 6 (.node k (.node a b))
def aux (i : Nat) (a : Tree) := tag (i+7) a

/- The same predicates in rule templates. -/
namespace P
open Pat
def tag (i : Nat) (a : Pat) : Pat := node (quote (numeral i)) a
def goal (k a : Pat) := tag 0 (node k a)
def atSlot (g i a : Pat) := tag 1 (node g (node i a))
def scope (g m : Pat) := tag 2 (node g m)
def typing (k g m a : Pat) := tag 3 (node k (node g (node m a)))
def legal (a : Pat) := tag 4 a
def below (a b : Pat) := tag 5 (node a b)
def convert (k a b : Pat) := tag 6 (node k (node a b))
def aux (i : Nat) (a : Pat) := tag (i+7) a
def arr (a b : Pat) := node (quote (numeral 1)) (node a b)
def meet (a b : Pat) := node (quote (numeral 2)) (node a b)
def varTm (i : Pat) := node leaf i
def lam (m : Pat) := node (node leaf leaf) m
def app (m n : Pat) := node (node (node leaf leaf) m) n
end P

/-- A proof of closure is separate from a typing, even at the empty basis.
    Untrusted variables are decoded by total functions. They need not be
    canonical encodings. Only the final input has to round-trip. -/
structure Meaning (α : Type) where
  read : Tree → α
  allowed : α → Prop
  order : α → α → Prop
  conversion : Tree → α → α → Prop
  has : Tree → List α → Rules.Tm → α → Prop
  extra : Nat → Tree → Prop := fun _ _ => False

def Meaning.interpret {α} (S : Meaning α) : Model := fun t =>
  let a := snd t
  match index (fst t) with
  | 0 => ∃ m, Rules.Scoped 0 m ∧ S.has (fst a) [] m (S.read (snd a))
  | 1 => (ctx S.read (fst a))[index (fst (snd a))]? = some (S.read (snd (snd a)))
  | 2 => Rules.Scoped (ctx S.read (fst a)).length (readTerm (snd a))
  | 3 => S.has (fst a) (ctx S.read (fst (snd a))) (readTerm (fst (snd (snd a))))
      (S.read (snd (snd (snd a))))
  | 4 => S.allowed (S.read a)
  | 5 => S.order (S.read (fst a)) (S.read (snd a))
  | 6 => S.conversion (fst a) (S.read (fst (snd a))) (S.read (snd (snd a)))
  | n+7 => S.extra n a

end FrontierResearch.Compiler
