import FrontierResearch.Family.Translation
import FrontierResearch.Family.Sound

/-! A separation in the opposite direction on the Ω-free input grammar. -/
namespace FrontierResearch.Family.Reverse
open Rules Ty Sys
variable {s : Sys} (z : Kit s)

def G (a b c d : Ty s) := meet (arr a (arr b w)) (arr c (arr d w))
def P := phi z.p
def J (a : Ty s) := G a (P z) a (P z)
def D := J z w
def S := G w (P z) (D z) w
def U := G w (J z (J z (P z))) (D z) (J z (S z))
def query := arr (J z (U z)) w

theorem shape : ∃ c, query z = arr c w ∧ Shape c := by
  have p : Shape (P z) := .high z.p
  have pair {A} (a : Shape A) : Shape (J z A) := .choice a p a p
  have d : Shape (D z) := pair .low
  have u : Shape (U z) := .choice .low (pair (pair p)) d (pair (.choice .low p d .low))
  exact ⟨_,rfl,pair u⟩

def call (i : Nat) (t : Tm) := Tm.app (.app (.var i) t) ident
def answer := Tm.lam (.lam (call 3 (call 1 (.var 0))))
def body := Tm.lam (.lam (call 0 answer))
def term := Tm.lam (call 0 body)

private theorem useJ {i Γ A t} (h : Γ[i]? = some (J dhm A)) (d : Has Γ t A) :
    Has Γ (call i t) w :=
  .app (.app (.sub (.var h) .left) d) (identity_phi Γ dhm.p)

/-- A low function in DHM can ignore both arguments. -/
private theorem skip {i Γ} (h : Γ[i]? = some (w : Ty DHM)) (t : Tm) :
    Has Γ (call i t) w := by
  have a {m u} (d : Has Γ m (w : Ty DHM)) : Has Γ (.app m u) w :=
    .app (.sub d (.scOut (show Universal DHM from trivial) (.inr rfl))) (.any _)
  exact a (a (.var h))

/-- λg. g (λx q. q (λy z. x (y z I) I) I) I. -/
theorem works : Inhab (query dhm) := by
  apply Exists.intro term
  refine ⟨by simp [term,body,answer,call,ident,Scoped],.lam (useJ rfl ?_)⟩
  apply Has.both
  · apply Has.lam
    apply Has.lam
    apply useJ rfl
    exact .both (.lam (.lam (skip rfl _))) (.lam (.lam (skip rfl _)))
  · apply Has.lam
    apply Has.lam
    apply useJ rfl
    exact .both (.lam (.lam (useJ rfl (skip rfl _)))) (.lam (.lam (useJ rfl (useJ rfl (.var rfl)))))

inductive Row where | a | b | c
open Row

/-- At most one of the three rows may end at ω. -/
def minority : Game Row where
  ok X := ¬ (X a ∧ X b ∨ X a ∧ X c ∨ X b ∧ X c)
  down h u v := u (v.imp (And.imp (h a) (h b))
    (Or.imp (And.imp (h a) (h c)) (And.imp (h b) (h c))))
  dual X := by
    by_cases x : X a <;> by_cases y : X b <;> by_cases z : X c <;> simp [x,y,z]

def col {α : Type} (x y z : α) : Row → α
  | a => x
  | b => y
  | c => z

private theorem atom_col (n : Nat) (f : Row → Bool) :
    Check z minority n (col (if f a then w else P z) (if f b then w else P z)
      (if f c then w else P z)) ↔ minority.ok (fun i => f i = true) := by
  rw [← atoms (g := minority) (z := z) (n := n) f]
  have eq : col (if f a then w else P z) (if f b then w else P z)
      (if f c then w else P z) = (fun i => if f i then w else P z) := by
    funext i; cases i <;> rfl
  rw [eq]
  rfl

private theorem first_col (e : s = HL ∨ s = CDZ) (n : Nat) :
    Check z minority (n+1) (col w (D z) (D z)) := by
  have bad : ¬ Check z minority n (col (P z) w w) :=
    fun h => (atom_col z n (col false true true)).mp h (.inr (.inr ⟨rfl,rfl⟩))
  have f : Check z minority (n+1) (fun i => arr (col (P z) w w i) (arr (P z) w)) :=
    arrow.mpr (fun h => (bad h).elim)
  apply monotone _ f
  intro i
  cases i with
  | a => exact fold_low z e
  | b | c => exact .pair .refl .refl

private theorem second_col (e : s = HL ∨ s = CDZ) (n : Nat) :
    Check z minority (n+1) (col (P z) w (D z)) := by
  have bad : ¬ Check z minority n (col w (P z) w) :=
    fun h => (atom_col z n (col true false true)).mp h (.inr (.inl ⟨rfl,rfl⟩))
  have f : Check z minority (n+1) (fun i => arr (col w (P z) w i) (col (P z) (arr (P z) w) (arr (P z) w) i)) :=
    arrow.mpr (fun h => (bad h).elim)
  apply monotone _ f
  intro i
  cases i with
  | a => exact .phiIn z.p
  | b => exact fold_low z e
  | c => exact .pair .refl .refl

private theorem liftJ {n : Nat} {A : Row → Ty s} (h : ¬ Check z minority n A) :
    Check z minority (n+1) (fun i => J z (A i)) :=
  monotone (fun _ => Sub.pair .refl .refl)
    (show Check z minority (n+1) (fun i => arr (A i) (arr (P z) w)) from
      arrow.mpr fun a => (h a).elim)

private theorem no_S (e : s = HL ∨ s = CDZ) (n : Nat) :
    ¬ Check z minority (n+2) (col (J z (P z)) (S z) (S z)) := by
  intro h
  have f : Check z minority (n+2)
      (fun i => arr (col (P z) w (D z) i) (arr (col (P z) (P z) w i) w)) := by
    apply monotone _ h
    intro i
    cases i
    · exact .left
    · exact .left
    · exact .right
  have v : Check z minority (n+1) (col (P z) (P z) w) :=
    (atom_col z _ (col false false true)).mpr (by simp [minority,col])
  exact low_false z minority _ (arrow.mp (arrow.mp f (second_col z e n)) v)

private theorem no_U (e : s = HL ∨ s = CDZ) (n : Nat) :
    ¬ Check z minority (n+4) (fun _ => U z) := by
  intro h
  let X := col w (D z) (D z)
  let Y := col (J z (P z)) (S z) (S z)
  have f : Check z minority (n+4) (fun i => arr (X i) (arr (J z (Y i)) w)) := by
    apply monotone _ h
    intro i
    cases i
    · exact .left
    · exact .right
    · exact .right
  exact low_false z minority _
    (arrow.mp (arrow.mp f (first_col z e (n+2))) (liftJ z (no_S z e n)))

theorem fails (e : s = HL ∨ s = CDZ) : ¬ Inhab (query z) := by
  intro t
  obtain ⟨n,h⟩ := necessary z minority t
  exact low_false z minority _ (arrow.mp (h (n+5) (Nat.le_add_right ..)) (liftJ z (no_U z e n)))

theorem separation : Inhab (query dhm) ∧ ¬ Inhab (query hl) ∧ ¬ Inhab (query cdz) :=
  ⟨works,fails hl (.inl rfl),fails cdz (.inr rfl)⟩

/-- Any prefix that works for every DHM query of this grammar via
    a bare proof in HL must itself fail to have an HL inhabitant. -/
theorem prefix_obstruction (P : Ty HL) (d : Inhab (arr P (query hl))) : ¬ Inhab P := by
  obtain ⟨m,c,f⟩ := d
  rintro ⟨t,p,h⟩
  exact separation.2.1 ⟨.app m t,⟨c,p⟩,.app f h⟩

end FrontierResearch.Family.Reverse
