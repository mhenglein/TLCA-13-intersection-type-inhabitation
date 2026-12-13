import FrontierResearch.Recognition.Order
import FrontierResearch.Family.Bare
import FrontierResearch.Control

namespace FrontierResearch.Recognition
open Computability Tree Rules Family

variable {s : Sys}

/-- The universal rule can discard the whole derivation of an arbitrary
    term. Its certificate must therefore be able to name any term. -/
def termTree : Tm → Tree
  | .var i => node leaf (numeral i)
  | .lam m => node (node leaf leaf) (termTree m)
  | .app m n => node (node (node leaf leaf) (termTree m)) (termTree n)

def readTerm : Tree → Tm
  | leaf => .var 0
  | node leaf i => .var (index i)
  | node (node leaf _) t => .lam (readTerm t)
  | node (node (node _ _) t) u => .app (readTerm t) (readTerm u)

@[simp] theorem read_term (m : Tm) : readTerm (termTree m) = m := by
  induction m <;> simp [readTerm, termTree, *]

inductive Mode where
  | full
  | bare

abbrev Typing (k : Mode) (Γ : List (Ty s)) (m : Tm) (A : Ty s) : Prop :=
  match k with
  | .full => Has Γ m A
  | .bare => Bare Γ m A

structure Fact (k : Mode) (Γ : List (Ty s)) where
  term : Tm
  type : Ty s
  why : Typing k Γ term type

variable {k : Mode} {Γ : List (Ty s)}

def variableAt (k : Mode) (Γ : List (Ty s)) (i : Nat) : Option (Fact k Γ) :=
  match h : Γ[i]? with
  | some A => some ⟨.var i, A, by cases k; exact Has.var h; exact Bare.var h⟩
  | none => none

theorem variableAt_ok {i A} (h : Γ[i]? = some A) (d : Typing k Γ (.var i) A) :
    variableAt k Γ i = some ⟨.var i,A,d⟩ := by
  unfold variableAt
  split <;> rename_i e <;> rw [h] at e <;> cases e
  rfl

def abstractTerm (a : Ty s) (x : Fact k (a :: Γ)) : Fact k Γ :=
  ⟨.lam x.term, .arr a x.type, by
    cases k
    · exact Has.lam x.why
    · exact Bare.lam x.why⟩

def applyTerm (x y : Fact k Γ) : Option (Fact k Γ) :=
  match x with
  | ⟨m, .arr a b, d⟩ =>
    if h : y.type = a then
      some ⟨.app m y.term, b, by
        have e : Typing k Γ y.term a := h ▸ y.why
        cases k
        · exact Has.app d e
        · exact Bare.app d e⟩
    else none
  | _ => none

def intersect (x y : Fact k Γ) : Option (Fact k Γ) :=
  if h : y.term = x.term then
    some ⟨x.term, .meet x.type y.type, by
      have e : Typing k Γ x.term y.type := h ▸ y.why
      cases k
      · exact Has.both x.why e
      · exact Bare.both x.why e⟩
  else none

def project (right : Bool) (x : Fact k Γ) : Option (Fact k Γ) :=
  match x with
  | ⟨m, .meet a b, d⟩ =>
    some ⟨m, if right then b else a, by
      cases right <;> cases k
      · exact Has.sub d .left
      · exact Bare.left d
      · exact Has.sub d .right
      · exact Bare.right d⟩
  | _ => none

def subsume (x : Fact .full Γ) (e : Edge s) : Option (Fact .full Γ) :=
  if h : x.type = e.src then
    some ⟨x.term, e.dst, Has.sub (h ▸ (show Has Γ x.term x.type from x.why)) e.why⟩
  else none

/-- A successful check returns a subject and a result type, together with
    an erased proof of that exact judgment. Binders extend the lookup context. -/
def check (k : Mode) (Γ : List (Ty s)) : Tree → Option (Fact k Γ)
  | node (node i a) b =>
    match index i with
    | 0 => variableAt k Γ (index a)
    | 1 => (check k (readType s a :: Γ) b).map (abstractTerm (readType s a))
    | 2 => do applyTerm (← check k Γ a) (← check k Γ b)
    | 3 => do intersect (← check k Γ a) (← check k Γ b)
    | 4 => do project false (← check k Γ a)
    | 5 => do project true (← check k Γ a)
    | 6 =>
      match k with
      | .bare => none
      | .full => do subsume (← check .full Γ a) (← order s b)
    | _ =>
      match k with
      | .bare => none
      | .full => if u : Universal s then some ⟨readTerm a, .top u, Has.any u⟩ else none
  | _ => none

theorem full_complete {m A} (d : Has Γ m A) :
    ∃ t, check .full Γ t = some ⟨m, A, d⟩ := by
  induction d with
  | @var _ i _ h => exact ⟨fork 0 (numeral i) leaf, by
      simp only [fork, check, index_numeral]; exact variableAt_ok h _⟩
  | @lam a _ _ _ _ f =>
    obtain ⟨t, h⟩ := f
    exact ⟨fork 1 (typeTree a) t, by
      simp only [fork, check, index_numeral]; rw [read_type, h]; rfl⟩
  | app _ _ f g =>
    obtain ⟨t, h⟩ := f
    obtain ⟨u, e⟩ := g
    exact ⟨fork 2 t u, by simp [fork, check, h, e, applyTerm]⟩
  | both _ _ f g =>
    obtain ⟨t, h⟩ := f
    obtain ⟨u, e⟩ := g
    exact ⟨fork 3 t u, by simp [fork, check, h, e, intersect]⟩
  | sub _ r f =>
    obtain ⟨t, h⟩ := f
    obtain ⟨u, e⟩ := order_complete r
    exact ⟨fork 6 t u, by simp [fork, check, h, e, subsume]⟩
  | @any _ m u => exact ⟨fork 7 (termTree m) leaf, by simp [fork, check, u]⟩

theorem bare_complete {m A} (d : Bare Γ m A) :
    ∃ t, check .bare Γ t = some ⟨m, A, d⟩ := by
  induction d with
  | @var _ i _ h => exact ⟨fork 0 (numeral i) leaf, by
      simp only [fork, check, index_numeral]; exact variableAt_ok h _⟩
  | @lam a _ _ _ _ f =>
    obtain ⟨t, h⟩ := f
    exact ⟨fork 1 (typeTree a) t, by
      simp only [fork, check, index_numeral]; rw [read_type, h]; rfl⟩
  | app _ _ f g =>
    obtain ⟨t, h⟩ := f
    obtain ⟨u, e⟩ := g
    exact ⟨fork 2 t u, by simp [fork, check, h, e, applyTerm]⟩
  | both _ _ f g =>
    obtain ⟨t, h⟩ := f
    obtain ⟨u, e⟩ := g
    exact ⟨fork 3 t u, by simp [fork, check, h, e, intersect]⟩
  | left _ f =>
    obtain ⟨t,h⟩ := f
    exact ⟨fork 4 t leaf, by simp [fork, check, h, project]⟩
  | right _ f =>
    obtain ⟨t,h⟩ := f
    exact ⟨fork 5 t leaf, by simp [fork, check, h, project]⟩

def closedAt (k : Nat) : Tm → Bool
  | .var i => decide (i < k)
  | .app m n => closedAt k m && closedAt k n
  | .lam m => closedAt (k+1) m

@[simp] theorem closedAt_iff (n : Nat) (m : Tm) : closedAt n m = true ↔ Scoped n m := by
  induction m generalizing n <;> simp [closedAt, Scoped, *]

def witness (k : Mode) (A : Ty s) (t : Tree) : Option Tm := do
  let x ← check k ([] : List (Ty s)) t
  if x.type = A ∧ closedAt 0 x.term then some x.term else none

/-- Stage n tests one certificate. A miss at n says nothing about later stages. -/
def attempt (k : Mode) (A : Ty s) (n : Nat) := witness k A (sample n)

/-- Even when a different term of the type has already been found, this
    enumeration continues to cover every closed subject individually. -/
theorem attempts_iff (k : Mode) (A : Ty s) (m : Tm) :
    (∃ n, attempt k A n = some m) ↔ Scoped 0 m ∧ Typing k [] m A := by
  constructor
  · rintro ⟨n, success⟩
    unfold attempt witness at success
    cases h : check k ([] : List (Ty s)) (sample n) with
    | none => simp [h] at success
    | some x =>
      simp [h] at success
      obtain ⟨⟨rfl,c⟩,rfl⟩ := success
      exact ⟨c,x.why⟩
  · rintro ⟨c,d⟩
    have has : ∃ t, check k [] t = some ⟨m,A,d⟩ := by
      cases k
      · exact full_complete d
      · exact bare_complete d
    obtain ⟨t,h⟩ := has
    obtain ⟨n,rfl⟩ := sample_surj t
    exact ⟨n, by simp [attempt,witness,h,c]⟩

theorem positive (A : Ty s) :
    (∃ n m, attempt .full A n = some m) ↔ Inhab A := by
  rw [exists_comm]
  exact exists_congr (attempts_iff .full A)

theorem plain_positive (A : Ty s) :
    (∃ n m, attempt .bare A n = some m) ↔ Plain A := by
  rw [exists_comm]
  exact exists_congr (attempts_iff .bare A)

end FrontierResearch.Recognition
