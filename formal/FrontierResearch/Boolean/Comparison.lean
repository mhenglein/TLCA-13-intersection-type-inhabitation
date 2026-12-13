import FrontierResearch.Boolean.Refine
import FrontierResearch.Boolean.Controls

universe u
namespace FrontierResearch.Boolean
open Frame

/-- Refine the current finite partition to answer every request on it. -/
structure Chain (B : BA.{u}) where
  M : Nat → Frame B
  prev : ∀ i, (M (i+1)).I → (M i).I
  keep : ∀ i, (M i).Projects (M (i+1)) (prev i)

namespace Chain
variable {B : BA.{u}} (R : Chain B) {i j n : Nat}

def Ready (q : Formula) (n : Nat) :=
  ∀ j, ∀ t ∈ (R.M j).tasks q n, (R.M (j+1)).Answers t

theorem start (A : Frame B) (q : Formula) (n : Nat) :
    ∃ R : Chain B, R.M 0 = A ∧ R.Ready q n := by
  obtain ⟨next,v⟩ := Classical.axiomOfChoice fun M : Frame B => M.batch (M.tasks q n)
  obtain ⟨f,b⟩ := Classical.axiomOfChoice v
  let chain : Nat → Frame B := Nat.rec A (fun _ x => next x)
  exact ⟨⟨chain,fun j => f (chain j),fun j => (b (chain j)).1⟩,rfl,
    fun j => (b (chain j)).2⟩

def prior (i : Nat) : (j : Nat) → i ≤ j → (R.M j).I → (R.M i).I
  | 0, h => by
    have e : i = 0 := by omega
    subst i
    exact id
  | j+1, h => if e : i = j+1 then e ▸ id else prior i j (by omega) ∘ R.prev j

theorem prior_same (i : Nat) (r : (R.M i).I) :
    R.prior i i (Nat.le_refl i) r = r := by
  cases i with
  | zero => rfl
  | succ n => simp [prior]

theorem prior_step {i j} (h : i ≤ j) (r : (R.M (j+1)).I) :
    R.prior i (j+1) (Nat.le.step h) r = R.prior i j h (R.prev j r) := by
  rw [prior,dif_neg (show i ≠ j+1 by omega)]
  rfl

theorem prior_comp {i j k} (h : i ≤ j) (e : j ≤ k) (r : (R.M k).I) :
    R.prior i j h (R.prior j k e r) = R.prior i k (Nat.le_trans h e) r := by
  induction e with
  | refl => rw [prior_same]
  | step d ih => rw [R.prior_step d,R.prior_step (Nat.le_trans h d),ih]

def tower : Tower where
  rows n := (R.M n).rows
  back := fun {i j} => R.prior i j
  same := R.prior_same
  comp := R.prior_comp

theorem projects (h : i ≤ j) : (R.M i).Projects (R.M j) (R.tower.back h) := by
  induction h with
  | refl =>
    intro r
    change B.Le _ ((R.M i).cell (R.prior i i _ r))
    rw [prior_same]
    exact B.le_refl _
  | step d ih =>
    intro r
    change B.Le _ ((R.M i).cell (R.prior _ _ (Nat.le.step d) r))
    rw [R.prior_step d]
    exact (R.keep _ r).trans (ih _)

theorem subready {p : List Nat} {w : Nat} {k : Fin w → Formula}
    (h : R.Ready (.split p w k) n) (u : Fin w) : R.Ready (k u) p.length :=
  fun j t a => h j t (subtask (i := u) a)

/-- Each algebraic failure has a witness already at the next stage.
    In the other direction a split from any later stage suffices. -/
theorem comparison (q : Formula) (h : R.Ready q n) (c : (R.M i).I → Fin n)
    (x : Fin n → B.El) (a : (R.M i).Describes c x) :
    q.Holds R.tower (i := i) (fun r => (c r).val) ↔ q.eval B x := by
  induction q generalizing n i with
  | yes => rfl
  | split p w k ih =>
    refine (R.tower.split_test (i := i) p k c).trans ?_
    constructor
    · intro v
      have g := h i _ (listed p k c)
      change (R.M (i+1)).Answer ((R.M i).colors c) (.split p w k) at g
      rw [((R.M i).colored c).unique a] at g
      rcases g with s | ⟨y,b,e,d,f⟩
      · exact s
      · have u : i ≤ i+1 := Nat.le_succ _
        exact False.elim (v (i+1) u d ((compatible (R.projects u) a f).mp b)
          (fun l => (ih l (R.subready h l) d y f).mpr (e l)))
    · intro v j e d u b
      have f := (R.M j).colored d
      exact v _ ((compatible (R.projects e) a f).mpr u)
        (fun l => (ih l (R.subready h l) d _ f).mp (b l))

theorem at_root (q : Formula) (h : R.Ready q 1) :
    q.Holds R.tower (i := 0) (fun _ => 0) ↔ q.eval B (n := 1) (fun _ => B.one) :=
  R.comparison q (i := 0) h (fun _ => 0) _ ⟨B.top_part,fun _ => B.inf_one _⟩

end Chain

/-- The tower may depend on the finite test. The algebra can have any
    cardinality, and can have atoms or be atomless. -/
theorem Formula.reflect (q : Formula) (B : BA.{u}) (h : B.zero ≠ B.one) :
    ∃ L : Tower, q.Holds L (i := 0) (fun _ => 0) ↔ q.eval B (n := 1) (fun _ => B.one) := by
  obtain ⟨R,_,g⟩ := Chain.start (Frame.root h) q 1
  exact ⟨R.tower,R.at_root q g⟩

theorem Formula.valid_iff (q : Formula) : q.Valid ↔ q.AlgebraValid.{u} := by
  refine ⟨?_,Tower.of_algebras⟩
  intro v B h
  obtain ⟨L,a⟩ := q.reflect B h
  exact a.mp (v L)

theorem algebra_reduction (A : S) : Rules.Inhab A ↔ (sentence A).AlgebraValid.{u} :=
  (reduction A).trans (sentence A).valid_iff

namespace Controls
open Rules

/-- Each strict projection drops the true row. -/
def dropping : Tower where
  rows _ := ⟨Bool,false,[false,true],fun x => by cases x <;> simp⟩
  back := fun {i j} _ r => if i = j then r else false
  same _ _ := by simp
  comp := by
    intro i j k h e r
    by_cases g : i = k
    · have : i = j := by omega
      simp [← this,← g]
    · by_cases a : i = j
      · simp [a,show j ≠ k by omega]
      · simp [a,g]

theorem vanished :
    dropping.cylinder.{0} (i := 0) (fun r => r = true) =
    dropping.cylinder.{0} (i := 0) (fun _ => False) :=
  (dropping.same_set ..).mpr ⟨1,by decide,by decide,fun _ => by simp [dropping]⟩

/-- With no labels the split is impossible in a nontrivial algebra. -/
theorem no_labels : (Formula.split [] 0 Fin.elim0).AlgebraValid.{u} := by
  apply (Formula.valid_iff _).mp
  intro L j _ d h
  have u := h (L.rows j).point
  simp at u

/-- Two equal parents with zero children still admit a split. On the
    one-color choice the other part is empty. -/
theorem empty_slot : ¬ (Formula.split [0,0] 0 Fin.elim0).AlgebraValid.{u} := by
  intro v
  exact (Formula.valid_iff _).mpr v two 0 (Nat.le_refl _) (fun _ => 0)
    (fun _ => rfl) (fun k => Fin.elim0 k)

theorem algebra_controls :
    (sentence T).AlgebraValid.{u} ∧ ¬ (sentence Ty.w).AlgebraValid.{u} ∧
    (sentence (Ty.arr (Ty.arr (Ty.arr Ty.w Ty.w) Ty.w) Ty.w)).AlgebraValid.{u} ∧
    ¬ (sentence pairType).AlgebraValid.{u} :=
  ⟨(Formula.valid_iff _).mp unrestricted,fun v => ground ((Formula.valid_iff _).mpr v),
   (Formula.valid_iff _).mp nested,fun v => opposite ((Formula.valid_iff _).mpr v)⟩

end Controls
end FrontierResearch.Boolean
