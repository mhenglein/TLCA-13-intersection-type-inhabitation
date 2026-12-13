import FrontierResearch.Tarski.Finite
namespace FrontierResearch.Tarski

def domain : Nat → Space
  | 0 => space Bool
  | n+1 =>
    let X := (domain n).T
    space (X × (X → X → Bool))

abbrev P (n : Nat) := (domain n).T
variable {n k : Nat}

def prev (x : P (n+1)) : P n := x.1
def allows (x : P (n+1)) (a b : P n) : Prop := x.2 a b = true
instance (x : P (n+1)) (a b : P n) : Decidable (allows x a b) :=
  inferInstanceAs (Decidable (x.2 a b = true))

theorem ext {x y : P (n+1)} (a : prev x = prev y)
    (b : ∀ i j, allows x i j ↔ allows y i j) : x = y :=
  Prod.ext a (funext fun i => funext fun j => Bool.eq_iff_iff.mpr (b i j))

def empty : (n : Nat) → P n
  | 0 => false
  | n+1 => (empty n, fun a b => decide (a = empty n ∧ b = empty n))

theorem empty_iff {a b : P n} :
    allows (empty (n+1)) a b ↔ a = empty n ∧ b = empty n := decide_eq_true_iff

def pos : (n : Nat) → P n → Bool
  | 0, x => x
  | n+1, x => pos n (prev x)

/-- The two children of a cut of a disjoint union are themselves
    disjoint unions, one summand from each old part. -/
def plus : (n : Nat) → P n → P n → P n
  | 0, x, y => x || y
  | n+1, x, y => (plus n (prev x) (prev y), fun a b =>
    decide (∃ i j k l : P n, allows x i j ∧ allows y k l ∧ plus n i k = a ∧ plus n j l = b))

theorem plus_iff {x y : P (n+1)} {a b : P n} :
    allows (plus (n+1) x y) a b ↔
      ∃ i j k l : P n, allows x i j ∧ allows y k l ∧ plus n i k = a ∧ plus n j l = b :=
  decide_eq_true_iff

@[simp] theorem pos_empty (n) : pos n (empty n) = false := by
  induction n with
  | zero => rfl
  | succ _ h => exact h

@[simp] theorem pos_plus (x y : P n) :
    pos n (plus n x y) = (pos n x || pos n y) := by
  induction n with
  | zero => rfl
  | succ _ h => exact h (prev x) (prev y)

@[simp] theorem plus_empty (x : P n) : plus n x (empty n) = x := by
  induction n with
  | zero => exact Bool.or_false x
  | succ n ih =>
    apply ext
    · exact ih (prev x)
    intro a b
    rw [plus_iff]
    simp [empty_iff,and_assoc,ih]

@[simp] theorem empty_plus (x : P n) : plus n (empty n) x = x := by
  induction n with
  | zero => exact Bool.false_or x
  | succ n ih =>
    apply ext
    · exact ih (prev x)
    intro a b
    rw [plus_iff]
    simp [empty_iff,and_assoc,ih]


/-- View just the first k levels. -/
def view (k : Nat) : (n : Nat) → k ≤ n → P n → P k
  | 0, h, x => by have e : k = 0 := by omega
                  subst k
                  exact x
  | n+1, _, x => if e : k = n+1 then e.symm ▸ x else view k n (by omega) (prev x)

@[simp] theorem view_self (h : n ≤ n) (x : P n) : view n n h x = x := by
  cases n with
  | zero => rfl
  | succ => simp [view]

theorem view_step (h : k ≤ n) (x : P (n+1)) :
    view k (n+1) (Nat.le.step h) x = view k n h (prev x) := by
  rw [view,dif_neg (show k ≠ n+1 by omega)]

@[simp] theorem view_empty (h : k ≤ n) :
    view k n h (empty n) = empty k := by
  induction h with
  | refl => simp
  | step e ih => rw [view_step e]; exact ih

@[simp] theorem view_plus (h : k ≤ n) (x y : P n) :
    view k n h (plus n x y) = plus k (view k n h x) (view k n h y) := by
  induction h with
  | refl => simp
  | step e ih => rw [view_step e,view_step e,view_step e]; exact ih (prev x) (prev y)

theorem prev_view (h : k+1 ≤ n) (x : P n) :
    prev (view (k+1) n h x) = view k n (Nat.le_of_succ_le h) x := by
  induction h with
  | refl => rw [view_self,view_step (Nat.le_refl _),view_self]
  | step e ih => rw [view_step e,view_step (Nat.le_of_succ_le e)]; exact ih (prev x)

end FrontierResearch.Tarski
