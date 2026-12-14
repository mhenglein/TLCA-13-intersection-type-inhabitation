import FrontierResearch.Boolean.FirstOrder
import FrontierResearch.Tarski.Realize

universe u
namespace FrontierResearch.Tarski
open Boolean FirstOrder
variable {m d : Nat} (B : BA.{u}) {x y z : B.El}

/-- A bit is the value of a Boolean expression on a region. -/
def Bit (x : B.El) (b : Bool) (z : B.El) : Prop :=
  if b then B.Le x z else ¬ B.Hit x z

def lit (b : Bool) (z : B.El) := if b then z else B.compl z

theorem bit_iff (b : Bool) : Bit B x b z ↔ B.Le x (lit B b z) := by
  cases b
  · exact (le_neg B).symm
  · rfl

theorem bit_down {b : Bool} (h : B.Le x y) (k : Bit B y b z) : Bit B x b z :=
  (bit_iff B b).mpr (h.trans ((bit_iff B b).mp k))

theorem bit_unique {a b : Bool} (e : B.Hit x y)
    (p : Bit B x a z) (q : Bit B y b z) : a = b := by
  cases a <;> cases b
  · rfl
  · exact False.elim (p (e.up q))
  · exact False.elim (q (e.symm.up p))
  · rfl

abbrev Bits (m : Nat) := Fin m → Bool
def old {X : Type u} (v : Fin (m+1) → X) : Fin m → X := fun i => v i.castSucc

def cell : {m : Nat} → (Fin m → B.El) → Bits m → B.El
  | 0, _, _ => B.one
  | m+1, ρ, c => B.inf (cell (old ρ) (old c)) (lit B (c (Fin.last m)) (ρ (Fin.last m)))

theorem cell_bit (ρ : Fin m → B.El) (c : Bits m) (i : Fin m) :
    Bit B (cell B ρ c) (c i) (ρ i) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.lastCases with
    | last => exact (bit_iff B _).mpr (B.le_last ..)
    | cast j => exact bit_down B (B.le_first ..) (ih (old ρ) (old c) j)

theorem cell_part (ρ : Fin m → B.El) : B.Part (cell B ρ) := by
  refine ⟨?_,fun c d h => funext fun i => bit_unique B h (cell_bit B ρ c i) (cell_bit B ρ d i)⟩
  intro u h
  induction m with
  | zero =>
    exact ⟨Fin.elim0,show B.inf u B.one ≠ B.zero by rwa [B.inf_one]⟩
  | succ m ih =>
    obtain ⟨c,g⟩ := ih (old ρ)
    let z := ρ (Fin.last m)
    let w := cell B (old ρ) c
    have f : ∃ b, B.Hit (B.inf u w) (lit B b z) := by
      by_cases p : B.Hit (B.inf u w) z
      · exact ⟨true,p⟩
      · have le := (le_neg B).mpr p
        exact ⟨false,fun e => g (le.symm.trans e)⟩
    obtain ⟨b,k⟩ := f
    refine ⟨Fin.lastCases b c,?_⟩
    have e : old (Fin.lastCases b c) = c := by funext i; simp [old]
    rw [cell,e,Fin.lastCases_last]
    have t := B.le_first (B.inf u w) (lit B b z)
    exact ((t.trans (B.le_first ..)).both ((t.trans (B.le_last ..)).both (B.le_last ..))).nonzero k

def bitEval (c : Bits m) : Term m → Bool
  | .zero => false
  | .one => true
  | .var i => c i
  | .inf a b => bitEval c a && bitEval c b
  | .sup a b => bitEval c a || bitEval c b
  | .compl a => !(bitEval c a)

theorem bit_inf {a b : Bool} (p : Bit B x a y) (q : Bit B x b z) :
    Bit B x (a && b) (B.inf y z) := by
  cases a
  · exact fun e => p (e.up (B.le_first ..))
  · cases b
    · exact fun e => q (e.up (B.le_last ..))
    · exact BA.Le.both p q

theorem bit_sup {a b : Bool} (p : Bit B x a y) (q : Bit B x b z) :
    Bit B x (a || b) (B.sup y z) := by
  cases a
  · cases b
    · exact fun e => (BA.hit_sup.mp e).elim p q
    · exact BA.Le.trans q (by rw [B.sup_comm];exact B.absorb ..)
  · exact BA.Le.trans p (B.absorb ..)

theorem term_bit (ρ : Fin m → B.El) (c : Bits m) (t : Term m) :
    Bit B (cell B ρ c) (bitEval c t) (t.eval B ρ) := by
  induction t with
  | zero => exact fun e => e (B.inf_zero _)
  | one => exact B.inf_one _
  | var i => exact cell_bit B ρ c i
  | inf a b f g => exact bit_inf B f g
  | sup a b f g => exact bit_sup B f g
  | compl a ih =>
    rw [bitEval,Term.eval]
    cases h : bitEval c a <;> rw [h] at ih
    · exact (le_neg B).mpr ih
    · exact fun e => (e.symm.up ih).symm (B.inf_compl _)

theorem eq_bits (ρ : Fin m → B.El) (a b : Term m) :
    a.eval B ρ = b.eval B ρ ↔
      ∀ c, cell B ρ c ≠ B.zero → bitEval c a = bitEval c b := by
  constructor
  · intro e c nz
    have p := term_bit B ρ c a
    rw [e] at p
    exact bit_unique B (show B.Hit _ _ by unfold BA.Hit; rwa [B.inf_self]) p (term_bit B ρ c b)
  · have le (t u : Term m) (e : ∀ c, cell B ρ c ≠ B.zero → bitEval c t = bitEval c u) :
        B.Le (t.eval B ρ) (u.eval B ρ) := by
      apply BA.le_of_hits
      intro x h
      obtain ⟨c,r⟩ := (cell_part B ρ).1 _ h
      have p := term_bit B ρ c t
      have q := term_bit B ρ c u
      rw [← e c r.right] at q
      cases g : bitEval c t <;> rw [g] at p q
      · exact False.elim (p (r.symm.up (B.le_last ..)))
      · exact (r.symm.up (B.le_first ..)).symm.up q
    intro e
    exact (le a b e).antisymm (le b a (fun c nz => (e c nz).symm))

/-- Simultaneous choices on disjoint cells give one new variable. -/
theorem combine (ρ : Fin m → B.El) (z : Bits m → B.El) :
    ∃ t, ∀ c, B.inf (cell B ρ c) t = B.inf (cell B ρ c) (z c) := by
  let x := cell B ρ
  let t := B.union Enum.items (fun c => B.inf (x c) (z c))
  have part := cell_part B ρ
  refine ⟨t,fun c => BA.Le.antisymm ?_ ?_⟩
  · apply BA.le_of_hits
    intro v e
    have r : B.Hit (B.inf v (B.inf (x c) t)) t := by
      have le := (B.le_last v (B.inf (x c) t)).trans (B.le_last ..)
      exact fun f => e (le.symm.trans f)
    obtain ⟨j,_,g⟩ := (BA.hit_union ..).mp r
    have a := (B.le_last v (B.inf (x c) t)).trans (B.le_first ..)
    have eq : c = j := part.2 _ _ ((g.up (B.le_first ..)).symm.up a).symm
    subst j
    exact (g.symm.up (B.le_first ..)).symm
  · exact (B.le_first ..).both (BA.le_of_hits fun v h =>
      (BA.hit_union ..).mpr ⟨c,Enum.mem c,h⟩)

/-- Evaluate with fuel bounding the remaining quantifier depth.
    Connecting branches of a binary connective keep the same fuel. -/
abbrev V (m d : Nat) := Bits m → P d
abbrev Cuts (m d : Nat) := Bits m → P d × P d

def branch (s : Cuts m d) (c : Bits (m+1)) :=
  if c (Fin.last m) then (s (old c)).1 else (s (old c)).2

def ok (x : V m (d+1)) (s : Cuts m d) :=
  ∀ c, allows (x c) (s c).1 (s c).2

instance (x : V m (d+1)) (s : Cuts m d) : Decidable (ok x s) := by
  unfold ok
  infer_instance

def bound : {m : Nat} → FirstOrder.Formula m → Nat
  | _, .truth | _, .falsity | _, .equal .. => 0
  | _, .and p q | _, .or p q | _, .imply p q => max (bound p) (bound q)
  | _, .not p => bound p
  | _, .all p => bound p + 1

def run : {m : Nat} → FirstOrder.Formula m → (d : Nat) → V m d → Bool
  | _, .truth, _, _ => true
  | _, .falsity, _, _ => false
  | _, .equal a b, d, x =>
      decide (∀ c, pos d (x c) = true → bitEval c a = bitEval c b)
  | _, .and p q, d, x => run p d x && run q d x
  | _, .or p q, d, x => run p d x || run q d x
  | _, .imply p q, d, x => !(run p d x) || run q d x
  | _, .not p, d, x => !(run p d x)
  | _, .all _, 0, _ => false
  | _, .all p, d+1, x => decide (∀ s, ok x s → run p d (branch s) = true)

noncomputable def vector (d : Nat) (ρ : Fin m → B.El) : V m d :=
  fun c => mark B d (cell B ρ c)

noncomputable def choice (d : Nat) (ρ : Fin m → B.El) (t : B.El) : Cuts m d :=
  fun c => (mark B d (B.inf (cell B ρ c) t),mark B d (B.inf (cell B ρ c) (B.compl t)))

theorem ok_choice (ρ : Fin m → B.El) (t : B.El) :
    ok (vector B (d+1) ρ) (choice B d ρ t) := fun _ => (mark_iff B).mpr ⟨t,rfl,rfl⟩

theorem branch_choice (ρ : Fin m → B.El) (t : B.El) :
    branch (choice B d ρ t) = vector B d (Fin.lastCases t ρ) := by
  funext c
  have e : old (Fin.lastCases t ρ) = ρ := by funext i; simp [old]
  unfold branch vector choice
  rw [cell,e,Fin.lastCases_last]
  cases c (Fin.last m) <;> rfl

theorem every_choice (ρ : Fin m → B.El) (s : Cuts m d) (h : ok (vector B (d+1) ρ) s) :
    ∃ t, choice B d ρ t = s := by
  obtain ⟨z,g⟩ := Classical.axiomOfChoice fun c => (mark_iff B).mp (h c)
  obtain ⟨t,e⟩ := combine B ρ z
  refine ⟨t,?_⟩
  funext c
  unfold choice
  rw [e c,neg_local B (e c),(g c).1,(g c).2]

theorem run_iff (p : FirstOrder.Formula m) (ρ : Fin m → B.El) (e : bound p ≤ d) :
    run p d (vector B d ρ) = true ↔ FirstOrder.Formula.Holds B ρ p := by
  induction p generalizing d with
  | truth => simp [run, FirstOrder.Formula.Holds]
  | falsity => simp [run, FirstOrder.Formula.Holds]
  | equal a b =>
    rw [run,decide_eq_true_iff,FirstOrder.Formula.Holds,eq_bits]
    simp only [vector,pos_mark]
  | and p q f g =>
    rw [bound,Nat.max_le] at e
    rw [run,FirstOrder.Formula.Holds,Bool.and_eq_true,f ρ e.1,g ρ e.2]
  | or p q f g =>
    rw [bound,Nat.max_le] at e
    rw [run,FirstOrder.Formula.Holds,Bool.or_eq_true,f ρ e.1,g ρ e.2]
  | imply p q f g =>
    rw [bound,Nat.max_le] at e
    rw [run,FirstOrder.Formula.Holds,← f ρ e.1,← g ρ e.2]
    cases run p d (vector B d ρ) <;> simp
  | not p f =>
    rw [bound] at e
    rw [run,FirstOrder.Formula.Holds,← f ρ e]
    cases run p d (vector B d ρ) <;> simp
  | all p ih =>
    rw [bound] at e
    cases d with
    | zero => exact False.elim (Nat.not_succ_le_zero _ e)
    | succ d =>
      rw [run,decide_eq_true_iff,FirstOrder.Formula.Holds]
      have a := Nat.le_of_succ_le_succ e
      constructor
      · intro h t
        have u := h _ (ok_choice B ρ t)
        rw [branch_choice] at u
        exact (ih _ a).mp u
      · intro h s b
        obtain ⟨t,rfl⟩ := every_choice B ρ s b
        rw [branch_choice]
        exact (ih _ a).mpr (h t)

end FrontierResearch.Tarski
