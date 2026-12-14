import FrontierResearch.Boolean.Algebra
import FrontierResearch.Tarski.Profile

universe u
namespace FrontierResearch.Tarski
open Boolean

variable (B : BA.{u}) {x y z w : B.El} {n k : Nat}

/-- Equality can be tested by the two principal lower sets. -/
theorem by_le (h : ∀ t, B.Le t x ↔ B.Le t y) : x = y :=
  ((h x).mp (B.le_refl _)).antisymm ((h y).mpr (B.le_refl _))

theorem le_meet : B.Le x (B.inf y z) ↔ B.Le x y ∧ B.Le x z :=
  ⟨fun e => ⟨e.trans (B.le_first ..),e.trans (B.le_last ..)⟩,fun e => e.1.both e.2⟩

theorem meet_self (x y : B.El) : B.inf x (B.inf x y) = B.inf x y := by
  apply by_le
  intro t
  simp [le_meet]

theorem le_neg : B.Le x (B.compl y) ↔ ¬ B.Hit x y := by
  constructor
  · intro a h
    exact (h.symm.up a) (B.inf_compl _)
  · intro a
    have hz : B.inf x y = B.zero := Classical.byContradiction a
    have r := B.inf_dist x y (B.compl y)
    rw [B.sup_compl,B.inf_one,hz,B.sup_comm,B.sup_zero] at r
    exact r.symm

theorem neg_local (e : B.inf x z = B.inf x w) :
    B.inf x (B.compl z) = B.inf x (B.compl w) := by
  apply by_le
  intro t
  rw [le_meet,le_meet]
  by_cases h : B.Le t x
  · have f (a : B.El) : B.Hit t (B.inf x a) ↔ B.Hit t a :=
      ⟨fun b => b.up (B.le_last ..),
        fun b => ((B.le_first ..).both (((B.le_first ..).trans h).both (B.le_last ..))).nonzero b⟩
    rw [le_neg,le_neg,← f z,← f w,e]
  · simp [h]

theorem glue (h : ¬ B.Hit x y) (z w : B.El) :
    B.inf x (B.sup (B.inf x z) (B.inf y w)) = B.inf x z := by
  have e : B.inf x (B.inf y w) = B.zero :=
    Classical.byContradiction fun t => h (BA.Hit.up t (B.le_first ..))
  rw [B.inf_dist,meet_self,e,B.sup_zero]

open Classical

/-- Semantic profiles use truth in the supplied algebra. Only the later
    certificate test is executed by the decision procedure. -/
noncomputable def mark : (n : Nat) → B.El → P n
  | 0, x => decide (x ≠ B.zero)
  | n+1, x => (mark n x, fun a b => decide (∃ y, mark n (B.inf x y) = a ∧
        mark n (B.inf x (B.compl y)) = b))

theorem mark_iff {a b : P n} : allows (mark B (n+1) x) a b ↔
    ∃ z, mark B n (B.inf x z) = a ∧ mark B n (B.inf x (B.compl z)) = b :=
  decide_eq_true_iff

theorem view_mark (h : k ≤ n) (x : B.El) : view k n h (mark B n x) = mark B k x := by
  induction h with
  | refl => simp
  | step e ih => rw [view_step e]; exact ih

theorem pos_mark : pos n (mark B n x) = true ↔ x ≠ B.zero := by
  induction n with
  | zero => exact decide_eq_true_iff
  | succ n ih => exact ih

theorem mark_empty : mark B n B.zero = empty n := by
  induction n with
  | zero => simp [mark,empty]; rfl
  | succ n ih =>
    apply ext
    · exact ih
    · intro i j
      rw [mark_iff,empty_iff]
      have f (x : B.El) : B.inf B.zero x = B.zero := by rw [B.inf_comm,B.inf_zero]
      constructor
      · rintro ⟨x,h,g⟩
        rw [f,ih] at h g
        exact ⟨h.symm,g.symm⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨B.zero,by rw [f,ih],by rw [f,ih]⟩

theorem mark_sum (n : Nat) (h : ¬ B.Hit x y) :
    mark B n (B.sup x y) = plus n (mark B n x) (mark B n y) := by
  induction n generalizing x y with
  | zero =>
    apply Bool.eq_iff_iff.mpr
    change pos 0 (mark B 0 (B.sup x y)) = true ↔ (pos 0 (mark B 0 x) || pos 0 (mark B 0 y)) = true
    rw [pos_mark,Bool.or_eq_true,pos_mark,pos_mark]
    constructor
    · intro e
      by_cases a : x = B.zero
      · exact Or.inr fun b => e (by rw [a,b,B.sup_zero])
      · exact Or.inl a
    · rintro (a|a)
      · exact (show B.Le x (B.sup x y) from B.absorb x y).nonzero a
      · exact (show B.Le y (B.sup x y) by rw [B.sup_comm];exact B.absorb ..).nonzero a
  | succ n ih =>
    have eq (z : B.El) : mark B n (B.inf (B.sup x y) z) =
        plus n (mark B n (B.inf x z)) (mark B n (B.inf y z)) := by
      rw [B.inf_comm,B.inf_dist,B.inf_comm z x,B.inf_comm z y]
      exact ih (fun e => h (((e.up (B.le_first ..)).symm.up (B.le_first ..)).symm))
    apply ext
    · exact ih h
    intro a b
    rw [mark_iff,plus_iff]
    constructor
    · rintro ⟨z,rfl,rfl⟩
      exact ⟨_,_,_,_,(mark_iff B).mpr ⟨z,rfl,rfl⟩,(mark_iff B).mpr ⟨z,rfl,rfl⟩,
        (eq z).symm,(eq _).symm⟩
    · rintro ⟨i,j,k,l,g,f,rfl,rfl⟩
      obtain ⟨z,rfl,rfl⟩ := (mark_iff B).mp g
      obtain ⟨w,rfl,rfl⟩ := (mark_iff B).mp f
      let t := B.sup (B.inf x z) (B.inf y w)
      have tx : B.inf x t = B.inf x z := glue B h z w
      have ty : B.inf y t = B.inf y w := by
        unfold t
        rw [B.sup_comm]
        exact glue B (fun e => h e.symm) w z
      exact ⟨t,by rw [eq,tx,ty],by rw [eq,neg_local B tx,neg_local B ty]⟩

theorem cut_sum (n) (x z : B.El) :
    plus n (mark B n (B.inf x z)) (mark B n (B.inf x (B.compl z))) = mark B n x := by
  have h : ¬ B.Hit (B.inf x z) (B.inf x (B.compl z)) :=
    fun e => ((e.up (B.le_last ..)).symm.up (B.le_last ..)).symm (B.inf_compl z)
  rw [← mark_sum B _ h,← B.inf_dist,B.sup_compl,B.inf_one]

end FrontierResearch.Tarski
