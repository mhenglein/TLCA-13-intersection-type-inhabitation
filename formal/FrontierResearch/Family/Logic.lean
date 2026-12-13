import FrontierResearch.Family.Sets

namespace FrontierResearch.Family

variable {D E : Type}

/-- A true flag binds index zero. A false flag leaves all variables alone. -/
def env (b : Bool) (ρ : Nat → D) (x : D) : Nat → D :=
  if b then fun | 0 => x | i+1 => ρ i else ρ

theorem mapEnv (f : D → E) (b : Bool) (ρ : Nat → D) (x : D) :
    (fun i => f (env b ρ x i)) = env b (fun i => f (ρ i)) (f x) := by
  funext i
  cases b <;> cases i <;> rfl

inductive Expr where
  | var (i : Nat)
  | cap (a b : Expr)
  | cup (a b : Expr)

def Expr.val (o : Ops D) (ρ : Nat → D) : Expr → D
  | .var i => ρ i
  | .cap a b => o.cap (a.val o ρ) (b.val o ρ)
  | .cup a b => o.cup (a.val o ρ) (b.val o ρ)

inductive Form where
  | test (x : Expr)
  | gate (bind : Bool) (a b : Form)

namespace Form

def holds (o : Ops D) (ρ : Nat → D) : Form → Prop
  | .test e => o.F (e.val o ρ)
  | .gate b A B => ∀ x, ¬ (holds o (env b ρ x) A ∧ holds o (env b ρ x) B)

def neg (A : Form) := gate false A A
def conj (A B : Form) := neg (gate false A B)
def imp (A B : Form) := gate false A (neg B)
def all (A : Form) := gate true (neg A) (neg A)
def someVal (A : Form) := neg (gate true A A)

variable {o : Ops D} {ρ : Nat → D} {A B : Form}

theorem dummy : (gate false A B).holds o ρ ↔ ¬ (A.holds o ρ ∧ B.holds o ρ) :=
  ⟨fun h => h (ρ 0),fun h _ => h⟩

@[simp] theorem neg_iff : (neg A).holds o ρ ↔ ¬ A.holds o ρ := by
  simp only [neg,dummy,and_self]

@[simp] theorem conj_iff : (conj A B).holds o ρ ↔ A.holds o ρ ∧ B.holds o ρ := by
  simp only [conj,neg_iff,dummy,Classical.not_not]

@[simp] theorem imp_iff : (imp A B).holds o ρ ↔ (A.holds o ρ → B.holds o ρ) := by
  simp only [imp,dummy,neg_iff,not_and,Classical.not_not]

@[simp] theorem all_iff : (all A).holds o ρ ↔ ∀ x, A.holds o (env true ρ x) := by
  change (∀ x, ¬ ((neg A).holds o (env true ρ x) ∧ (neg A).holds o (env true ρ x))) ↔ _
  simp only [and_self,neg_iff,Classical.not_not]

@[simp] theorem some_iff : (someVal A).holds o ρ ↔ ∃ x, A.holds o (env true ρ x) := by
  rw [someVal,neg_iff]
  change (¬ ∀ x, ¬ (A.holds o (env true ρ x) ∧ A.holds o (env true ρ x))) ↔ _
  simp only [and_self,← not_exists,Classical.not_not]

end Form
end FrontierResearch.Family
