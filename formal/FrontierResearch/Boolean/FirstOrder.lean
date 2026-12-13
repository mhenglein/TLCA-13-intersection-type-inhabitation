import FrontierResearch.Boolean.Algebra

universe u
namespace FrontierResearch.Boolean

/-! A small, ordinary first-order language for Boolean algebras.

The variable index is a `Fin` so that every term is well scoped by
construction.  The compiler below is deliberately syntax-directed; it does
not use a decision procedure or a model-search oracle.
-/
namespace FirstOrder

inductive Term (n : Nat) where
  | var : Fin n → Term n
  | zero : Term n
  | one : Term n
  | inf : Term n → Term n → Term n
  | sup : Term n → Term n → Term n
  | compl : Term n → Term n

inductive Formula : Nat → Type where
  | truth : Formula n
  | falsity : Formula n
  | equal : Term n → Term n → Formula n
  | and : Formula n → Formula n → Formula n
  | or : Formula n → Formula n → Formula n
  | imply : Formula n → Formula n → Formula n
  | not : Formula n → Formula n
  | all : Formula (n + 1) → Formula n

namespace Term

def eval (B : BA.{u}) (ρ : Fin n → B.El) : Term n → B.El
  | .var i => ρ i
  | .zero => B.zero
  | .one => B.one
  | .inf a b => B.inf (eval B ρ a) (eval B ρ b)
  | .sup a b => B.sup (eval B ρ a) (eval B ρ b)
  | .compl a => B.compl (eval B ρ a)

def lift : Term n → Term (n + 1)
  | .var i => .var i.castSucc
  | .zero => .zero
  | .one => .one
  | .inf a b => .inf (lift a) (lift b)
  | .sup a b => .sup (lift a) (lift b)
  | .compl a => .compl (lift a)

def weaken (k : Nat) : Term n → Term (n + k)
  | .var i => .var (i.castAdd k)
  | .zero => .zero
  | .one => .one
  | .inf a b => .inf (weaken k a) (weaken k b)
  | .sup a b => .sup (weaken k a) (weaken k b)
  | .compl a => .compl (weaken k a)

@[simp] theorem eval_lift (B : BA.{u}) (ρ : Fin n → B.El) (z : B.El) (t : Term n) :
    eval B (Fin.lastCases z ρ) (lift t) = eval B ρ t := by
  induction t with
  | var i =>
    change Fin.lastCases z ρ i.castSucc = ρ i
    simp
  | zero => rfl
  | one => rfl
  | inf a b ia ib => simp [Term.eval, Term.lift, ia, ib]
  | sup a b ia ib => simp [Term.eval, Term.lift, ia, ib]
  | compl a ia => simp [Term.eval, Term.lift, ia]

@[simp] theorem eval_last (B : BA.{u}) (ρ : Fin n → B.El) (z : B.El) :
    eval B (Fin.lastCases z ρ) (.var (Fin.last n)) = z := by
  change Fin.lastCases z ρ (Fin.last n) = z
  simp

end Term

namespace Formula

def Holds (B : BA.{u}) (ρ : Fin n → B.El) : Formula n → Prop
  | .truth => True
  | .falsity => False
  | .equal a b => Term.eval B ρ a = Term.eval B ρ b
  | .and p q => Holds B ρ p ∧ Holds B ρ q
  | .or p q => Holds B ρ p ∨ Holds B ρ q
  | .imply p q => Holds B ρ p → Holds B ρ q
  | .not p => ¬ Holds B ρ p
  | .all p => ∀ z, Holds B (Fin.lastCases z ρ) p

def castCtx {n m : Nat} (h : n = m) : Formula n → Formula m := fun p => h ▸ p

def allMany {n : Nat} : (k : Nat) → Formula (n + k) → Formula n
  | 0, p => p
  | k + 1, p => allMany k (.all p)

def andFin {n : Nat} : (k : Nat) → (Fin k → Formula n) → Formula n
  | 0, _ => .truth
  | k + 1, f => .and (f 0) (andFin k (fun i => f i.succ))

def orFin {n : Nat} : (k : Nat) → (Fin k → Formula n) → Formula n
  | 0, _ => .falsity
  | k + 1, f => .or (f 0) (orFin k (fun i => f i.succ))

end Formula

def envAppend {B : BA.{u}} (ρ : Fin n → B.El) :
    (k : Nat) → (Fin k → B.El) → Fin (n + k) → B.El
  | 0, _ => ρ
  | k + 1, ys =>
    Fin.lastCases (ys (Fin.last k))
      (fun i => envAppend ρ k (fun j => ys j.castSucc) i)

@[simp] theorem envAppend_old {B : BA.{u}} (ρ : Fin n → B.El) (ys : Fin k → B.El) (i : Fin n) :
    envAppend ρ k ys (i.castAdd k) = ρ i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hcast : Fin.castAdd (k + 1) i = (Fin.castAdd k i).castSucc := by
      apply Fin.ext
      rfl
    rw [hcast]
    simp [envAppend, ih]

@[simp] theorem envAppend_new {B : BA.{u}} (ρ : Fin n → B.El) (ys : Fin k → B.El) (j : Fin k) :
    envAppend ρ k ys (Fin.natAdd n j) = ys j := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [envAppend]
    · simp only [envAppend, Fin.lastCases_castSucc, Fin.natAdd_castSucc]
      exact ih (fun i => ys i.castSucc) j

@[simp] theorem envAppend_last {B : BA.{u}} (ρ : Fin n → B.El) (ys : Fin k → B.El) (z : B.El) :
    envAppend ρ (k + 1) (Fin.lastCases z ys) =
      Fin.lastCases z (envAppend ρ k ys) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [envAppend]
  · simp [envAppend]

@[simp] theorem Term.eval_weaken (B : BA.{u}) (ρ : Fin n → B.El) (ys : Fin k → B.El)
    (t : Term n) :
    Term.eval B (envAppend ρ k ys) (Term.weaken k t) = Term.eval B ρ t := by
  induction t with
  | var i => simp [Term.eval, Term.weaken]
  | zero => rfl
  | one => rfl
  | inf a b ia ib => simp [Term.eval, Term.weaken, ia, ib]
  | sup a b ia ib => simp [Term.eval, Term.weaken, ia, ib]
  | compl a ia => simp [Term.eval, Term.weaken, ia]

@[simp] theorem Term.eval_new (B : BA.{u}) (ρ : Fin n → B.El) (ys : Fin k → B.El)
    (j : Fin k) :
    Term.eval B (envAppend ρ k ys) (.var (Fin.natAdd n j)) = ys j := by
  change envAppend ρ k ys (Fin.natAdd n j) = ys j
  exact envAppend_new ρ ys j

@[simp] theorem Formula.Holds_castCtx {n m : Nat} (h : n = m) (B : BA.{u})
    (ρ : Fin m → B.El) (p : Formula n) :
    Formula.Holds B ρ (Formula.castCtx h p) =
      Formula.Holds B (fun i => ρ (Fin.cast h i)) p := by
  cases h
  rfl

theorem Formula.holds_andFin (B : BA.{u}) (ρ : Fin n → B.El) (k : Nat)
    (f : Fin k → Formula n) :
    Formula.Holds B ρ (Formula.andFin k f) ↔ ∀ i, Formula.Holds B ρ (f i) := by
  induction k with
  | zero =>
    constructor
    · intro _ i
      exact Fin.elim0 i
    · intro _
      simp [Formula.andFin, Formula.Holds]
  | succ k ih =>
    constructor
    · intro h i
      change Formula.Holds B ρ (f 0) ∧
        Formula.Holds B ρ (Formula.andFin k (fun j => f j.succ)) at h
      refine Fin.cases h.1 ?_ i
      intro j
      exact (ih (fun j => f j.succ)).mp h.2 j
    · intro h
      change Formula.Holds B ρ (f 0) ∧
        Formula.Holds B ρ (Formula.andFin k (fun j => f j.succ))
      exact ⟨h 0, (ih (fun j => f j.succ)).mpr (fun j => h j.succ)⟩

theorem Formula.holds_orFin (B : BA.{u}) (ρ : Fin n → B.El) (k : Nat)
    (f : Fin k → Formula n) :
    Formula.Holds B ρ (Formula.orFin k f) ↔ ∃ i, Formula.Holds B ρ (f i) := by
  induction k with
  | zero =>
    constructor
    · intro h
      change False at h
      exact False.elim h
    · rintro ⟨i, _⟩
      exact Fin.elim0 i
  | succ k ih =>
    constructor
    · intro h
      change Formula.Holds B ρ (f 0) ∨
        Formula.Holds B ρ (Formula.orFin k (fun j => f j.succ)) at h
      rcases h with h | h
      · exact ⟨0, h⟩
      · rcases (ih (fun j => f j.succ)).mp h with ⟨i, hi⟩
        exact ⟨i.succ, hi⟩
    · rintro ⟨i, hi⟩
      revert hi
      refine Fin.cases ?_ ?_ i
      · intro hi
        exact Or.inl hi
      · intro j hi
        exact Or.inr ((ih (fun j => f j.succ)).mpr ⟨j, hi⟩)

theorem Formula.holds_allMany (B : BA.{u}) (ρ : Fin n → B.El) (k : Nat)
    (p : Formula (n + k)) :
    Formula.Holds B ρ (Formula.allMany k p) ↔
      ∀ ys : Fin k → B.El, Formula.Holds B (envAppend ρ k ys) p := by
  induction k with
  | zero =>
    constructor
    · intro h _
      simpa [Formula.allMany, envAppend] using h
    · intro h
      have hp := h (fun i => Fin.elim0 i)
      simpa [Formula.allMany, envAppend] using hp
  | succ k ih =>
    constructor
    · intro h ys
      have h' : ∀ xs : Fin k → B.El,
          Formula.Holds B (envAppend ρ k xs) (.all p) := (ih (.all p)).mp h
      have hz := h' (fun i => ys i.castSucc)
      have hz' := hz (ys (Fin.last k))
      have hy : Fin.lastCases (ys (Fin.last k)) (fun i => ys i.castSucc) = ys := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [← hy, envAppend_last]
      exact hz'
    · intro h
      apply (ih (.all p)).mpr
      intro xs
      intro z
      have hz := h (Fin.lastCases z xs)
      change Formula.Holds B (Fin.lastCases z (envAppend ρ k xs)) p
      rw [← envAppend_last]
      exact hz

/-! The finite Boolean-algebra conditions used by one split. -/

def hit {n : Nat} (a b : Term n) : Formula n :=
  .not (.equal (.inf a b) .zero)

def coverage {k : Nat} (ys : Fin k → Term n) : Formula n :=
  .all (.imply
    (.not (.equal (.var (Fin.last n)) .zero))
    (Formula.orFin k (fun j =>
      .not (.equal
        (.inf (.var (Fin.last n)) (Term.lift (ys j))) .zero))))

def disjointAt {k : Nat} (ys : Fin k → Term n) (i j : Fin k) : Formula n :=
  if i = j then .truth else .not (hit (ys i) (ys j))

def disjoint {k : Nat} (ys : Fin k → Term n) : Formula n :=
  Formula.andFin k (fun i => Formula.andFin k (fun j => disjointAt ys i j))

def part {k : Nat} (ys : Fin k → Term n) : Formula n :=
  .and (coverage ys) (disjoint ys)

def parentAt (parents : List Nat) {n : Nat}
    (x : Fin n → Term m) (ys : Fin parents.length → Term m)
    (i : Fin n) (j : Fin parents.length) : Formula m :=
  if parents.get j = i.val then .truth else .not (hit (x i) (ys j))

def parentCondition (parents : List Nat) {n : Nat}
    (x : Fin n → Term m) (ys : Fin parents.length → Term m) : Formula m :=
  Formula.andFin n (fun i =>
    Formula.andFin parents.length (fun j => parentAt parents x ys i j))

def splitCondition (parents : List Nat) {n : Nat}
    (x : Fin n → Term m) (ys : Fin parents.length → Term m) : Formula m :=
  .and (part ys) (parentCondition parents x ys)

def compileAt : FrontierResearch.Boolean.Formula →
    {r n : Nat} → (Fin r → Term n) -> Formula n
  | .yes, _, _, _ => .truth
  | .split parents width children, r, n, x =>
    let k := parents.length
    let x' : Fin r → Term (n + k) := fun i => Term.weaken k (x i)
    let ys : Fin k → Term (n + k) := fun j => .var (Fin.natAdd n j)
    Formula.allMany k <|
      .imply (splitCondition parents x' ys)
        (.not (Formula.andFin width
          (fun i => compileAt (children i) (r := k) (n := n + k) ys)))

def compile (q : FrontierResearch.Boolean.Formula) : Formula 0 :=
  compileAt q (r := 1) (n := 0) (fun _ => .one)

def ValidAll (p : Formula 0) : Prop :=
  ∀ B : BA.{u}, Formula.Holds B (fun i => Fin.elim0 i) p

def GuardedValid (p : Formula 0) : Prop :=
  ∀ B : BA.{u}, B.zero ≠ B.one → Formula.Holds B (fun i => Fin.elim0 i) p

def nontrivial : Formula 0 := .not (.equal .zero .one)

def guard (p : Formula 0) : Formula 0 := .imply nontrivial p

@[simp] theorem holds_hit (B : BA.{u}) (ρ : Fin n → B.El) (a b : Term n) :
    Formula.Holds B ρ (hit a b) ↔ B.Hit (Term.eval B ρ a) (Term.eval B ρ b) := by
  rfl

@[simp] theorem eval_new_hit (B : BA.{u}) (ρ : Fin n → B.El) (ys : Fin k → Term n)
    (z : B.El) (j : Fin k) :
    Term.eval B (Fin.lastCases z ρ)
        (.inf (.var (Fin.last n)) (Term.lift (ys j))) =
      B.inf z (Term.eval B ρ (ys j)) := by
  simp [Term.eval]

theorem holds_coverage (B : BA.{u}) (ρ : Fin n → B.El) (ys : Fin k → Term n) :
    Formula.Holds B ρ (coverage ys) ↔
      ∀ u, u ≠ B.zero → ∃ j, B.Hit u (Term.eval B ρ (ys j)) := by
  constructor
  · intro h u hu
    unfold coverage at h
    have h' : Formula.Holds B (Fin.lastCases u ρ)
        (Formula.orFin k (fun j =>
          .not (.equal (.inf (.var (Fin.last n)) (Term.lift (ys j))) .zero))) := by
      have hu' : Formula.Holds B (Fin.lastCases u ρ)
          (.not (.equal (.var (Fin.last n)) .zero)) := by
        simpa [Formula.Holds, Term.eval] using hu
      exact h u hu'
    obtain ⟨j, hj⟩ := (Formula.holds_orFin B (Fin.lastCases u ρ) k _).mp h'
    refine ⟨j, ?_⟩
    simpa [Formula.Holds, Term.eval, BA.Hit] using hj
  · intro h
    unfold coverage
    intro u hu
    apply (Formula.holds_orFin B (Fin.lastCases u ρ) k _).mpr
    have hu' : u ≠ B.zero := by
      simpa [Formula.Holds, Term.eval] using hu
    obtain ⟨j, hj⟩ := h u hu'
    refine ⟨j, ?_⟩
    simpa [Formula.Holds, Term.eval, BA.Hit] using hj

theorem holds_disjoint (B : BA.{u}) (ρ : Fin n → B.El) (ys : Fin k → Term n) :
    Formula.Holds B ρ (disjoint ys) ↔
      ∀ i j, B.Hit (Term.eval B ρ (ys i)) (Term.eval B ρ (ys j)) → i = j := by
  unfold disjoint
  rw [Formula.holds_andFin]
  constructor
  · intro h i j
    have hij := (Formula.holds_andFin B ρ k (fun j => disjointAt ys i j)).mp (h i) j
    by_cases e : i = j
    · intro _
      exact e
    · intro hijt
      have hn : ¬ B.Hit (Term.eval B ρ (ys i)) (Term.eval B ρ (ys j)) := by
        unfold disjointAt at hij
        rw [if_neg e] at hij
        simpa [Formula.Holds] using hij
      exact False.elim (hn hijt)
  · intro h i
    apply (Formula.holds_andFin B ρ k (fun j => disjointAt ys i j)).mpr
    intro j
    by_cases e : i = j
    · simp [disjointAt, e, Formula.Holds]
    · have hn := h i j
      have hn' : ¬ B.Hit (Term.eval B ρ (ys i)) (Term.eval B ρ (ys j)) :=
        fun hh => e (hn hh)
      unfold disjointAt
      rw [if_neg e]
      simpa [Formula.Holds] using hn'

theorem holds_part (B : BA.{u}) (ρ : Fin n → B.El) (ys : Fin k → Term n) :
    Formula.Holds B ρ (part ys) ↔
      B.Part (fun j => Term.eval B ρ (ys j)) := by
  unfold part BA.Part
  rw [Formula.Holds]
  constructor
  · rintro ⟨hc, hd⟩
    constructor
    · exact (holds_coverage B ρ ys).mp hc
    · exact (holds_disjoint B ρ ys).mp hd
  · rintro ⟨hc, hd⟩
    exact ⟨(holds_coverage B ρ ys).mpr hc, (holds_disjoint B ρ ys).mpr hd⟩

theorem holds_parentCondition (B : BA.{u}) (ρ : Fin n → B.El)
    (parents : List Nat) (x : Fin r → Term n)
    (ys : Fin parents.length → Term n) :
    Formula.Holds B ρ (parentCondition parents x ys) ↔
      ∀ i j, B.Hit (Term.eval B ρ (x i)) (Term.eval B ρ (ys j)) →
        parents.get j = i.val := by
  unfold parentCondition
  rw [Formula.holds_andFin]
  constructor
  · intro h i j
    have hij := (Formula.holds_andFin B ρ parents.length
      (fun j => parentAt parents x ys i j)).mp (h i) j
    by_cases e : parents.get j = i.val
    · intro _
      exact e
    · intro hijt
      have hn : ¬ B.Hit (Term.eval B ρ (x i)) (Term.eval B ρ (ys j)) := by
        unfold parentAt at hij
        rw [if_neg e] at hij
        simpa [Formula.Holds] using hij
      exact False.elim (hn hijt)
  · intro h i
    apply (Formula.holds_andFin B ρ parents.length
      (fun j => parentAt parents x ys i j)).mpr
    intro j
    by_cases e : parents.get j = i.val
    · unfold parentAt
      rw [if_pos e]
      simp [Formula.Holds]
    · have hn := h i j
      have hn' : ¬ B.Hit (Term.eval B ρ (x i)) (Term.eval B ρ (ys j)) :=
        fun hh => e (hn hh)
      unfold parentAt
      rw [if_neg e]
      simpa [Formula.Holds] using hn'

theorem holds_splitCondition (B : BA.{u}) (ρ : Fin n → B.El)
    (parents : List Nat) (x : Fin r → Term n)
    (ys : Fin parents.length → Term n) :
    Formula.Holds B ρ (splitCondition parents x ys) ↔
      B.Split parents (fun i => Term.eval B ρ (x i))
        (fun j => Term.eval B ρ (ys j)) := by
  unfold splitCondition BA.Split
  rw [Formula.Holds]
  constructor
  · rintro ⟨hp, hh⟩
    exact ⟨(holds_part B ρ ys).mp hp, (holds_parentCondition B ρ parents x ys).mp hh⟩
  · rintro ⟨hp, hh⟩
    exact ⟨(holds_part B ρ ys).mpr hp,
      (holds_parentCondition B ρ parents x ys).mpr hh⟩

theorem compileAt_correct (B : BA.{u}) (q : FrontierResearch.Boolean.Formula)
    (ρ : Fin n → B.El) (x : Fin r → Term n) :
    Formula.Holds B ρ (compileAt q x) ↔
      q.eval B (fun i => Term.eval B ρ (x i)) := by
  induction q generalizing n r ρ x with
  | yes => rfl
  | split parents width children ih =>
    dsimp [compileAt]
    rw [Formula.holds_allMany]
    constructor
    · intro h y hs
      have hbody := h y
      change Formula.Holds B (envAppend ρ parents.length
          (fun j => y j))
          (.imply (splitCondition parents
            (fun i => Term.weaken parents.length (x i))
            (fun j => .var (Fin.natAdd n j)))
            (.not (Formula.andFin width
              (fun i => compileAt (children i)
                (r := parents.length) (n := n + parents.length)
                (fun j => .var (Fin.natAdd n j)))))) at hbody
      have hs' : B.Split parents
          (fun i => Term.eval B (envAppend ρ parents.length y)
            (Term.weaken parents.length (x i)))
          (fun j => Term.eval B (envAppend ρ parents.length y)
            (.var (Fin.natAdd n j))) := by
        simpa using hs
      have hsplit := (holds_splitCondition B
        (envAppend ρ parents.length y) parents
        (fun i => Term.weaken parents.length (x i))
        (fun j => .var (Fin.natAdd n j))).mpr hs'
      have hy : (fun i => Term.eval B (envAppend ρ parents.length y)
          (.var (Fin.natAdd n i))) = y := by
        funext i
        simp
      have hnot := hbody hsplit
      intro hall
      apply hnot
      apply (Formula.holds_andFin B
        (envAppend ρ parents.length y) width _).mpr
      intro i
      apply (ih i (ρ := envAppend ρ parents.length y)
        (x := fun j => .var (Fin.natAdd n j))).mpr
      simpa [hy] using hall i
    · intro h y
      intro hsFO
      have hs' := (holds_splitCondition B
        (envAppend ρ parents.length y) parents
        (fun i => Term.weaken parents.length (x i))
        (fun j => .var (Fin.natAdd n j))).mp hsFO
      have hs : B.Split parents
          (fun i => Term.eval B ρ (x i)) y := by
        simpa using hs'
      have hy : (fun i => Term.eval B (envAppend ρ parents.length y)
          (.var (Fin.natAdd n i))) = y := by
        funext i
        simp
      have hbody := h y hs
      intro hchildren
      have hci : ∀ i : Fin width,
          Formula.Holds B (envAppend ρ parents.length y)
            (compileAt (children i)
              (r := parents.length) (n := n + parents.length)
              (fun j => .var (Fin.natAdd n j))) := by
        exact (Formula.holds_andFin B
          (envAppend ρ parents.length y) width _).mp hchildren
      have hci' : ∀ i : Fin width, (children i).eval B y := by
        intro i
        simpa [hy] using (ih i (ρ := envAppend ρ parents.length y)
          (x := fun j => .var (Fin.natAdd n j))).mp (hci i)
      exact hbody hci'

theorem validAll_guard (p : Formula 0) :
    ValidAll.{u} (guard p) ↔ GuardedValid.{u} p := by
  unfold ValidAll GuardedValid guard nontrivial
  constructor
  · intro h B hne
    have hp := h B (by simp [Formula.Holds, Term.eval, hne])
    exact hp
  · intro h B
    intro hne
    exact h B (by simpa [Formula.Holds, Term.eval] using hne)

theorem guarded_reduction (q : FrontierResearch.Boolean.Formula) :
    GuardedValid.{u} (compile q) ↔
      FrontierResearch.Boolean.Formula.AlgebraValid.{u} q := by
  constructor
  · intro h B hne
    have hc := h B hne
    have hq := (compileAt_correct B q (fun i => Fin.elim0 i)
      (fun _ => .one)).mp hc
    simpa [Term.eval] using hq
  · intro h B hne
    apply (compileAt_correct B q (fun i => Fin.elim0 i)
      (fun _ => .one)).mpr
    simpa [Term.eval] using h B hne

theorem first_order_reduction (q : FrontierResearch.Boolean.Formula) :
    ValidAll.{u} (guard (compile q)) ↔
      FrontierResearch.Boolean.Formula.AlgebraValid.{u} q := by
  exact (validAll_guard (compile q)).trans (guarded_reduction q)

end FirstOrder

end FrontierResearch.Boolean
