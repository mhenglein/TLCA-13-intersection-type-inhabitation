import FrontierResearch.Boolean.Paths

namespace FrontierResearch.Boolean
open Rules Ty Sys

/-- Refinements can delete or copy rows. Pullback sends subsets to subsets. -/
structure Tower where
  rows : Nat → Rows
  back : ∀ {i j : Nat}, i ≤ j → (rows j).I → (rows i).I
  same : ∀ i (r : (rows i).I), back (Nat.le_refl i) r = r
  comp : ∀ {i j k : Nat} (h : i ≤ j) (e : j ≤ k) (r : (rows k).I),
    back h (back e r) = back (Nat.le_trans h e) r

/-- Both the search and the algebra construction provide just the previous
    row of each new row. A row may have many successors, or none. -/
structure Refinement where
  rows : Nat → Rows
  prev : ∀ i, (rows (i+1)).I → (rows i).I

namespace Refinement
variable (R : Refinement)

def prior (i : Nat) : (j : Nat) → i ≤ j → (R.rows j).I → (R.rows i).I
  | 0, h => by
    have e := Nat.eq_zero_of_le_zero h
    subst i
    exact id
  | j+1, h => if e : i = j+1 then e ▸ id
      else prior i j (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h e)) ∘ R.prev j

theorem prior_same (i : Nat) (r : (R.rows i).I) :
    R.prior i i (Nat.le_refl i) r = r := by
  cases i with
  | zero => rfl
  | succ n => simp [prior]

theorem prior_step {i j} (h : i ≤ j) (r : (R.rows (j+1)).I) :
    R.prior i (j+1) (Nat.le.step h) r = R.prior i j h (R.prev j r) := by
  rw [prior,dif_neg (Nat.ne_of_lt (Nat.lt_succ_of_le h))]
  rfl

theorem prior_comp {i j k} (h : i ≤ j) (e : j ≤ k) (r : (R.rows k).I) :
    R.prior i j h (R.prior j k e r) = R.prior i k (Nat.le_trans h e) r := by
  induction e with
  | refl => rw [prior_same]
  | step d ih => rw [R.prior_step d,R.prior_step (Nat.le_trans h d),ih]

def tower : Tower where
  rows := R.rows
  back := fun {i j} => R.prior i j
  same := R.prior_same
  comp := R.prior_comp

end Refinement

namespace Tower
variable (L : Tower)

abbrev Row (i : Nat) := (L.rows i).I
abbrev Col (i : Nat) := L.Row i → S

/-- A path selection may first pass to any finer stage.
    A successful selection for the opponent has only passing domains. -/
def test : Nat → {i : Nat} → L.Col i → Prop
  | 0, _, _ => True
  | n+1, i, C => ∀ j (h : i ≤ j) (p : L.Row j → Path),
      (∀ r, p r ∈ paths (C (L.back h r))) →
      ¬ ∀ k : Nat, test n (i := j) (fun r => slot (p r) k)

variable {L} {i j : Nat} {C D : L.Col i}

theorem stable (d : Nat) (b : ∀ r, rank (C r) ≤ d) {n m : Nat}
    (hn : d ≤ n) (hm : d ≤ m) : L.test n C ↔ L.test m C := by
  induction d generalizing n m i with
  | zero =>
    have all (l : Nat) : L.test l C := by
      cases l with
      | zero => trivial
      | succ l =>
        intro j h p hp _
        let r := (L.rows j).point
        exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (smaller (hp r) 0) (b _))
    exact iff_of_true (all n) (all m)
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        simp only [test]
        apply forall_congr'
        intro j
        apply forall_congr'
        intro h
        apply forall_congr'
        intro p
        apply forall_congr'
        intro hp
        apply not_congr
        apply forall_congr'
        intro k
        apply ih _ (Nat.le_of_succ_le_succ hn) (Nat.le_of_succ_le_succ hm)
        exact fun r => Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (smaller (hp r) k) (b _))

def Good (L : Tower) {i : Nat} (C : L.Col i) : Prop :=
  L.test ((L.rows i).bound (fun r => rank (C r))) C

theorem at_depth {n} (b : ∀ r, rank (C r) ≤ n) : L.Good C ↔ L.test n C := by
  let d := (L.rows i).bound (fun r => rank (C r))
  have l : ∀ r, rank (C r) ≤ d := (L.rows i).le_bound _
  exact stable (min d n) (fun r => Nat.le_min.mpr ⟨l r,b r⟩)
    (Nat.min_le_left ..) (Nat.min_le_right ..)

theorem spec : L.Good C ↔ ∀ j (h : i ≤ j) (p : L.Row j → Path),
    (∀ r, p r ∈ paths (C (L.back h r))) →
    ¬ ∀ k : Nat, L.Good (i := j) (fun r => slot (p r) k) := by
  let d := (L.rows i).bound (fun r => rank (C r))
  have b : ∀ r, rank (C r) ≤ d := (L.rows i).le_bound _
  rw [show L.Good C ↔ L.test (d+1) C from
      stable d b (Nat.le_refl _) (Nat.le_succ _),test]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro h
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  apply not_congr
  apply forall_congr'
  intro k
  exact (at_depth (fun r => Nat.le_of_lt (Nat.lt_of_lt_of_le
    (smaller (hp r) k) (b _)))).symm

theorem pull (h : i ≤ j) (g : L.Good C) :
    L.Good (i := j) (fun r => C (L.back h r)) := by
  apply spec.mpr
  intro k e p hp
  apply spec.mp g k (Nat.le_trans h e) p
  intro r
  rw [← L.comp h e]
  exact hp r

theorem top_good (L : Tower) (i : Nat) : L.Good (i := i) (fun _ => T) := by
  apply spec.mpr
  intro j _ p hp
  have h := hp (L.rows j).point
  simp [paths,T] at h

theorem bottom_fails (L : Tower) (i : Nat) : ¬ L.Good (i := i) (fun _ => w) := by
  intro g
  apply spec.mp g i (Nat.le_refl _) (fun _ => []) (fun _ => by simp [paths])
  intro k
  simpa only [empty_slot] using top_good L i

theorem monotone (u : ∀ r, Sub (C r) (D r)) (g : L.Good C) : L.Good D := by
  have aux (n : Nat) {i} {C D : L.Col i} (u : ∀ r, Sub (C r) (D r)) :
      L.test n C → L.test n D := by
    induction n generalizing i with
    | zero => exact id
    | succ n ih =>
      intro h j e p hp a
      obtain ⟨q,H⟩ := Classical.axiomOfChoice (fun r => project (u _) (hp r))
      apply h j e q (fun r => (H r).1)
      intro k
      exact ih (fun r => (H r).2 k) (a k)
  let f r := max (rank (C r)) (rank (D r))
  have b := (L.rows i).le_bound f
  exact (at_depth (C := D) (fun r => Nat.le_trans (Nat.le_max_right ..) (b r))).mpr
    (aux _ u ((at_depth (C := C) (fun r => Nat.le_trans (Nat.le_max_left ..) (b r))).mp g))

end Tower

end FrontierResearch.Boolean
