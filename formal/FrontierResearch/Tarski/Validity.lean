import FrontierResearch.Tarski.Evaluate

universe u
namespace FrontierResearch.Tarski
open Boolean
variable {n : Nat}

/- Instead of enumerating subsets of the space of profiles, delete
   candidates until all local requests can be answered. -/
def Keep (l : List (P n)) (x : P n) :=
  (pos n x = false → x = empty n) ∧
  (∀ i : Fin n, let y := view (i.val+1) n i.isLt x
                allows y (prev y) (empty i.val) ∧ allows y (empty i.val) (prev y)) ∧
  (∀ g : Request n, g.Asked x →
    ∃ a b, a ∈ l ∧ b ∈ l ∧ plus n a b = x ∧ g.Fits a b)

instance (l : List (P n)) (x : P n) : Decidable (Keep l x) := by unfold Keep; infer_instance

def prune (l : List (P n)) := l.filter (fun x => decide (Keep l x))

def settle : Nat → List (P n) → List (P n)
  | 0, l => l
  | k+1, l => let t := prune l
              if t.length = l.length then l else settle k t

theorem retained (l : List (P n)) (k : Nat) {S : P n → Bool} (h : Supported S)
    (sub : ∀ s, S s = true → s ∈ l) : ∀ s, S s = true → s ∈ settle k l := by
  induction k generalizing l with
  | zero => exact sub
  | succ k ih =>
    rw [settle]
    split
    · exact sub
    apply ih
    intro s m
    apply List.mem_filter.mpr
    have p := h.2 _ m
    refine ⟨sub s m,decide_eq_true ⟨p.1,p.2.1,?_⟩⟩
    intro g a
    obtain ⟨x,y,f,t,e,r⟩ := p.2.2 g a
    exact ⟨x,y,sub x f,sub y t,e,r⟩

theorem stable (l : List (P n)) (k : Nat) (le : l.length ≤ k) :
    prune (settle k l) = settle k l := by
  induction k generalizing l with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (by omega : l.length = 0)]
    rfl
  | succ k ih =>
    have sub : (prune l).Sublist l := List.filter_sublist
    rw [settle]
    split
    · next e => exact sub.eq_of_length e
    · next e => exact ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne sub.length_le e) le))

def roots (n : Nat) : List (P n) :=
  let l := Enum.items (α := P n)
  settle l.length l

theorem roots_iff (x : P n) : x ∈ roots n ↔ ∃ B : BA.{u}, mark B n B.one = x := by
  have every (s : P n) (h : possible s = true) : s ∈ roots n := by
    obtain ⟨S,g,f⟩ := (possible_iff s).mp h
    exact retained _ _ g (fun a _ => Enum.mem a) s f
  rw [← spectrum]
  refine ⟨?_,every x⟩
  intro e
  have a : empty n ∈ roots n := by
    rw [← mark_empty Controls.boolBA]
    exact every _ (mark_possible ..)
  let S (z : P n) := decide (z ∈ roots n)
  refine (possible_iff x).mpr ⟨S,⟨decide_eq_true a,?_⟩,decide_eq_true e⟩
  intro s m
  have mem : s ∈ prune (roots n) := by
    rw [show prune (roots n) = roots n from stable _ _ (Nat.le_refl _)]
    exact of_decide_eq_true m
  have h : Keep (roots n) s := of_decide_eq_true (List.mem_filter.mp mem).2
  refine ⟨h.1,h.2.1,?_⟩
  intro g p
  obtain ⟨i,j,l,r,b,f⟩ := h.2.2 g p
  exact ⟨i,j,decide_eq_true l,decide_eq_true r,b,f⟩

/-- Decide validity over all Boolean algebras, including the trivial one. -/
def valid (p : FirstOrder.Formula 0) : Bool :=
  (roots (bound p)).all fun x => run p (bound p) (fun _ => x)

theorem valid_iff (p : FirstOrder.Formula 0) :
    valid p = true ↔ FirstOrder.ValidAll.{u} p := by
  rw [valid,List.all_eq_true]
  constructor
  · intro h B
    apply (run_iff B p _ (Nat.le_refl _)).mp
    exact h (mark B (bound p) B.one) ((roots_iff.{u} _).mpr ⟨B,rfl⟩)
  · intro v x e
    obtain ⟨B,rfl⟩ := (roots_iff.{u} x).mp e
    exact (run_iff B p Fin.elim0 (Nat.le_refl _)).mpr (v B)

/-- Closed Sc inhabitation, with no call to an external decision procedure. -/
def sc (A : S) := valid (firstOrder A)

theorem sc_iff (A : S) : sc A = true ↔ Rules.Inhab A :=
  (valid_iff.{0} _).trans (first_order_reduction.{0} A).symm

def decideSc (A : S) : Decidable (Rules.Inhab A) := decidable_of_iff _ (sc_iff A)


def decideValid (p : FirstOrder.Formula 0) : Decidable (FirstOrder.ValidAll.{u} p) :=
  decidable_of_iff _ (valid_iff.{u} p)

open Rules Controls

/-- Check both outcomes without evaluating a tower of finite function spaces. -/
theorem sc_controls :
    sc T = true ∧ sc Ty.w = false ∧
    sc (Ty.arr (Ty.arr (Ty.arr Ty.w Ty.w) Ty.w) Ty.w) = true ∧
    sc pairType = false := by
  obtain ⟨a,b,c,d⟩ := Controls.output_controls.{0}
  exact ⟨(valid_iff.{0} (firstOrder T)).mpr a,
    Bool.eq_false_iff.mpr (b ∘ (valid_iff.{0} (firstOrder Ty.w)).mp),
    (valid_iff.{0} (firstOrder (Ty.arr (Ty.arr (Ty.arr Ty.w Ty.w) Ty.w) Ty.w))).mpr c,
    Bool.eq_false_iff.mpr (d ∘ (valid_iff.{0} (firstOrder pairType)).mp)⟩

end FrontierResearch.Tarski
