import FrontierResearch.Family.Translation
import FrontierResearch.Family.Sound
import FrontierResearch.Family.Saturate

namespace FrontierResearch.Family
open Rules Ty
variable {s : Sys} {I : Type}

def asSets (σ : I → Nat → Bool) : Nat → I → Prop := fun j i => σ i j = true

theorem sets_env (σ : I → Nat → Bool) (b : Bool) (f : I → Bool) :
    asSets (fun i => env b (σ i) (f i)) = env b (asSets σ) (fun i => f i = true) := by
  funext i
  cases b <;> cases i <;> rfl

theorem masks_iff {P : (I → Prop) → Prop} :
    (∀ f : I → Bool, P (fun i => f i = true)) ↔ ∀ X, P X := by
  classical
  refine ⟨fun h X => ?_,fun h _ => h _⟩
  simpa using h (fun i => decide (X i))

/-- A column of environments may use different finite data at each slot. -/
def Admissible (c : Choices I) (σ : I → Nat → Bool) :=
  ∀ j, c.mem (fun i => σ i j)

variable {c : Choices I} {σ : I → Nat → Bool}

theorem Admissible.extend (a : Admissible c σ) (b : Bool) {f} (h : c.mem f) :
    Admissible c (fun i => env b (σ i) (f i)) := by
  intro j
  cases b
  · exact a j
  · cases j
    · exact h
    · exact a _

theorem Admissible.val (a : Admissible c σ) (e : Expr) :
    c.mem (fun i => e.val bits (σ i)) := by
  induction e with
  | var j => exact a j
  | cap _ _ f g => exact c.map₂ f g (· && ·)
  | cup _ _ f g => exact c.map₂ f g (· || ·)

theorem Admissible.ty (a : Admissible c σ) (z : Kit s) (A : Form) :
    c.mem (fun i => A.ty z (σ i)) := by
  induction A generalizing σ with
  | test e => exact c.map (a.val e) (fun v => if v then w else phi z.p)
  | gate b A B ha hb =>
    have arm (d : Bool) := c.map₂ (ha (a.extend b (c.const d)))
      (hb (a.extend b (c.const d))) (fun x y => arr x (arr y w))
    exact c.map₂ (arm true) (arm false) meet

namespace Board

/-- The same gate law holds for unrestricted and finitely supported moves. -/
theorem gate {z : Kit s} {g : Board z I} (a : Admissible g.moves σ)
    (b : Bool) (A B : Form) (n : Nat) :
    Check z g (n+1) (fun i => (Form.gate b A B).ty z (σ i)) ↔
    ∀ f : I → Bool, g.moves.mem f →
      ¬ (Check z g n (fun i => A.ty z (env b (σ i) (f i))) ∧
         Check z g n (fun i => B.ty z (env b (σ i) (f i)))) := by
  have arm (d : Bool) := g.moves.map₂ ((a.extend b (g.moves.const d)).ty z A)
    ((a.extend b (g.moves.const d)).ty z B) (fun x y => arr x (arr y w))
  simp only [Form.ty]
  rw [meetTest (arm true) (arm false)]
  apply forall_congr'
  intro f
  apply forall_congr'
  intro h
  let τ := fun i => env b (σ i) (f i)
  have eq : (fun i => if f i then
      arr (A.ty z (env b (σ i) true)) (arr (B.ty z (env b (σ i) true)) w)
    else arr (A.ty z (env b (σ i) false)) (arr (B.ty z (env b (σ i) false)) w)) =
      (fun i => arr (A.ty z (τ i)) (arr (B.ty z (τ i)) w)) := by
    funext i; unfold τ; cases f i <;> rfl
  rw [eq,arrow ((a.extend b h).ty z A),arrow ((a.extend b h).ty z B)]
  exact ⟨fun t v => low_false z g _ (t v.1 v.2),fun t x y => False.elim (t ⟨x,y⟩)⟩

theorem expr_sets (accept : (I → Prop) → Prop) (σ : I → Nat → Bool) (e : Expr) :
    e.val (Ops.sets accept) (asSets σ) = fun i => e.val bits (σ i) = true := by
  induction e with
  | var _ => rfl
  | cap _ _ a b | cup _ _ a b =>
    funext i
    rw [Expr.val,a,b]
    simp [bits,Expr.val,Ops.sets]

variable (z : Kit s) (g : Board z I) (free : g.moves = .free)
include free

theorem compile_sets (A : Form) (σ : I → Nat → Bool) (n : Nat) (r : A.depth ≤ n) :
    Check z g n (fun i => A.ty z (σ i)) ↔ A.holds g.ops (asSets σ) := by
  induction A generalizing σ n with
  | test e =>
    rw [Form.holds,Board.ops,expr_sets]
    exact atoms _ (by rw [free]; trivial)
  | gate b A B ha hb =>
    cases n with
    | zero => simp [Form.depth] at r
    | succ n =>
      have u := Nat.max_le.mp (Nat.le_of_succ_le_succ r)
      have a : Admissible g.moves σ := by rw [free]; exact fun _ => trivial
      rw [gate a,Form.holds,← masks_iff]
      apply forall_congr'
      intro f
      let τ := fun i => env b (σ i) (f i)
      rw [ha τ n u.1,hb τ n u.2,← sets_env σ b f]
      exact ⟨fun h => h (by rw [free]; trivial),fun h _ => h⟩

theorem refute {A : Form} (h : A.holds g.ops (fun _ _ => False)) : ¬ Inhab (target z A) := by
  intro d
  have u := at_rank z g d (rank_target z A)
  let σ : I → Nat → Bool := fun _ _ => false
  have c : A.holds g.ops (asSets σ) := by
    rw [show asSets σ = (fun _ _ => False) by funext x i; simp [asSets,σ]]
    exact h
  exact low_false z g _ ((arrow (g.moves.const _)).mp u
    ((compile_sets z g free A σ A.depth (Nat.le_refl _)).mpr c))

end Board

theorem expr_sets (g : Game I) (σ : I → Nat → Bool) (e : Expr) :
    e.val g.ops (asSets σ) = fun i => e.val bits (σ i) = true :=
  Board.expr_sets g.ok σ e

variable (z : Kit s) (g : Game I)

theorem compile_sets (A : Form) (σ : I → Nat → Bool) (n : Nat) (r : A.depth ≤ n) :
    Check z g n (fun i => A.ty z (σ i)) ↔ A.holds g.ops (asSets σ) :=
  board_iff.symm.trans (Board.compile_sets z (g.board z) rfl A σ n r)

theorem refute {A : Form} (h : A.holds g.ops (fun _ _ => False)) : ¬ Inhab (target z A) :=
  Board.refute z (g.board z) rfl h

/- A failed typing supplies a structure on mask expressions. -/

def maskOps (T : Column s → Prop) : Ops Mask where
  cap := .cap
  cup := .cup
  F x := T ((Cell.atom x).run z)

def Form.code (z : Kit s) (T : Column s → Prop) (ρ : Nat → Mask) : Form → Cell
  | .test e => .atom (e.val (maskOps z T) ρ)
  | .gate b A B =>
    .gate (A.code z T (env b ρ (.bit true))) (B.code z T (env b ρ (.bit true)))
      (A.code z T (env b ρ (.bit false))) (B.code z T (env b ρ (.bit false)))

variable (T : Column s → Prop)

theorem expr_mask (ρ : Nat → Mask) (r : Row) (e : Expr) :
    (e.val (maskOps z T) ρ).run r = e.val bits (fun i => (ρ i).run r) := by
  induction e with
  | var _ => rfl
  | cap _ _ a b | cup _ _ a b => simp only [Expr.val,maskOps,Mask.run,bits] at *; rw [a,b]

theorem run_code (A : Form) (ρ : Nat → Mask) (r : Row) :
    (A.code z T ρ).run z r = A.ty z (fun i => (ρ i).run r) := by
  induction A generalizing ρ with
  | test e => simp only [Form.code,Cell.run,expr_mask,Form.ty]
  | gate b A B a c =>
    simp only [Form.code,Cell.run,a,c,Form.ty]
    rw [mapEnv (fun x : Mask => x.run r) b ρ (.bit true),
        mapEnv (fun x : Mask => x.run r) b ρ (.bit false)]
    rfl

theorem choose_code (A : Form) (b : Bool) (ρ : Nat → Mask) (x : Mask) :
    pick x ((A.code z T (env b ρ (.bit true))).run z)
        ((A.code z T (env b ρ (.bit false))).run z) =
      (A.code z T (env b ρ x)).run z := by
  funext r
  simp only [pick,run_code]
  rw [mapEnv (fun y : Mask => y.run r) b ρ x,
      mapEnv (fun y : Mask => y.run r) b ρ (.bit true),
      mapEnv (fun y : Mask => y.run r) b ρ (.bit false)]
  cases x.run r <;> rfl

theorem compile_masks (u : UniversalNand z T) (A : Form) (ρ : Nat → Mask) :
    T ((A.code z T ρ).run z) ↔ A.holds (maskOps z T) ρ := by
  induction A generalizing ρ with
  | test _ => rfl
  | gate b A B a c =>
    rw [Form.code,u,Form.holds]
    apply forall_congr'
    intro x
    rw [choose_code,choose_code,a,c]

theorem extract_plain {A : Form} (h : ¬ Plain (target z A)) :
    ∃ o : Ops Mask, A.holds o (fun _ => .bit false) := by
  obtain ⟨P,hp,u⟩ := saturate_plain z (A.ty z (fun _ => false)) h
  refine ⟨maskOps z P,(compile_masks z P u A _).mp ?_⟩
  rw [funext (run_code z P A (fun _ => .bit false))]
  exact hp

theorem extract {A : Form} (h : ¬ Inhab (target z A)) :
    ∃ o : Ops Mask, A.holds o (fun _ => .bit false) :=
  extract_plain z (fun d => h d.inhab)

theorem replace_ty {t : Sys} (x : Kit t) (B : Form) (ρ : Nat → Bool) :
    replace .w (.phi z.p) (B.ty x ρ) = B.ty z ρ := by
  induction B generalizing ρ with
  | test e => unfold Form.ty; split <;> rfl
  | gate b A B f g => simp only [Form.ty,replace,f,g]

end FrontierResearch.Family
