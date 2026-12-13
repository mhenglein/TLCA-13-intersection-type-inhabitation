import FrontierResearch.Recursive.Machine

namespace FrontierResearch.Stacks
open Rules Ty Sys
open Recursive.Machine (Code Env pack push)

def tail (σ : Env) : Env := fun n => σ (n+1)

inductive Runs : Code → Env → Nat → Prop where
  | free : Runs (.free i) σ i
  | app : Runs f (push x σ) i → Runs (.app f x) σ i
  | lam : Runs (pack (push (σ 0) ρ) m) (tail σ) i → Runs (.funC m ρ) σ i

theorem unique {c σ i j} (h : Runs c σ i) (k : Runs c σ j) : i = j := by
  induction h generalizing j with
  | free => cases k; rfl
  | app _ ih => cases k with | app f => exact ih f
  | lam _ ih => cases k with | lam f => exact ih f

variable {s : Sys} {A B : Ty s} {P : Nat → Prop} {c : Code}

def Good (P : Nat → Prop) (c : Code) : Ty s → Prop
  | w => ∀ σ, ∃ i, Runs c σ i ∧ P i
  | phi _ | top _ => True
  | meet A B => Good P c A ∧ Good P c B
  | arr A B => ∀ x, Good P x A → Good P (.app c x) B

theorem push_tail (σ : Env) : push (σ 0) (tail σ) = σ := by
  funext i
  cases i <;> rfl

theorem omegaIn (all : ∀ x, Good P x A) (h : Good P c (arr A w)) :
    Good P c (s := s) w := by
  intro σ
  obtain ⟨i,r,p⟩ := h (σ 0) (all _) (tail σ)
  cases r with
  | app g => exact ⟨i,by rw [push_tail] at g; exact g,p⟩

theorem omegaOut (h : Good P c (s := s) w) : Good P c (arr A w) := by
  intro x _ σ
  obtain ⟨i,r,p⟩ := h (push x σ)
  exact ⟨i,.app r,p⟩

theorem mono (other : s ≠ HR) (u : Sub A B) (h : Good P c A) : Good P c B := by
  induction u generalizing c with
  | refl => exact h
  | trans _ _ f g => exact g (f h)
  | left => exact h.1
  | right => exact h.2
  | pair _ _ f g => exact ⟨f h,g h⟩
  | variance _ _ f g => exact fun x t => g (h x (f t))
  | dist => exact fun x t => ⟨h.1 x t,h.2 x t⟩
  | greatest _ | phiIn _ | wPhi _ => exact True.intro
  | etaTop _ | phiOut _ => exact fun _ _ => True.intro
  | hlIn p _ => exact omegaIn (A := phi p) (fun _ => True.intro) h
  | scIn u _ => exact omegaIn (A := top u) (fun _ => True.intro) h
  | hlOut _ _ | scOut _ _ => exact omegaOut h
  | iIn _ e | iOut _ e => exact False.elim (other e)

def Before (c d : Code) := ∀ σ i, Runs d σ i → Runs c σ i

theorem lift {d} (e : Before c d) (h : Good P d A) : Good P c A := by
  induction A generalizing c d with
  | w =>
    intro σ
    obtain ⟨i,r,p⟩ := h σ
    exact ⟨i,e _ _ r,p⟩
  | phi _ | top _ => trivial
  | meet _ _ f g => exact ⟨f e h.1,g e h.2⟩
  | arr _ _ _ g =>
    intro x t
    apply g _ (h x t)
    intro σ i r
    cases r with | app a => exact .app (e _ _ a)

def Fits (P : Nat → Prop) (ρ : Env) (Γ : List (Ty s)) :=
  ∀ i A, Γ[i]? = some A → Good P (ρ i) A

theorem sound (other : s ≠ HR) {Γ m ρ} (d : Has Γ m A) (h : Fits P ρ Γ) :
    Good P (pack ρ m) A := by
  induction d generalizing ρ with
  | var v => exact h _ _ v
  | app _ _ f g => exact f h _ (g h)
  | both _ _ f g => exact ⟨f h,g h⟩
  | sub _ u f => exact mono other u (f h)
  | any _ => trivial
  | lam _ ih =>
    intro x t
    refine lift (d := pack (push x ρ) _) ?_ (ih ?_)
    · intro σ i r
      exact .app (.lam r)
    · intro i A v
      cases i with
      | zero =>
        have e := Option.some.inj v
        cases e
        exact t
      | succ j => exact h j A v

inductive Slot (s : Sys) where
  | strict
  | phi (ok : s ≠ Sc)
  | top (ok : Universal s)

def domain : Slot s → Ty s
  | .strict => w
  | .phi p => phi p
  | .top u => top u

abbrev Row (s : Sys) := List (Slot s)

def chain : Row s → Ty s
  | [] => w
  | a :: xs => arr (domain a) (chain xs)

def Ask : Row s → Nat → Prop
  | [], _ => False
  | a :: _, 0 => a = .strict
  | _ :: xs, i+1 => Ask xs i

def labels (j : Nat) : Env := fun i => .free (j+i)

theorem consume (xs : Row s) (j : Nat)
    (test : ∀ i, Ask xs i → P (j+i)) (h : Good P c (chain xs)) :
    ∃ i, Runs c (labels j) i ∧ P i := by
  induction xs generalizing j c with
  | nil => exact h _
  | cons a xs ih =>
    have u : Good P (.free j) (domain a) := by
      cases a with
      | strict => exact fun _ => ⟨j,.free,test 0 rfl⟩
      | phi _ | top _ => trivial
    have t : ∀ i, Ask xs i → P (j+1+i) := by
      intro i v
      rw [Nat.add_right_comm, Nat.add_assoc]
      exact test (i+1) v
    obtain ⟨i,r,p⟩ := ih (c := .app c (.free j)) (j+1) t (h _ u)
    have eq : push (.free j) (labels (j+1)) = labels j := by
      funext n
      cases n with
      | zero => rfl
      | succ n => simp [labels,push,Nat.add_assoc,Nat.add_comm 1]
    cases r with
    | app g => exact ⟨i,by rw [eq] at g; exact g,p⟩

theorem observed (other : s ≠ HR) {m} (xs : Row s) (d : Has [] m (chain xs)) :
    ∃ i, Runs (pack Code.free m) (labels 0) i ∧ Ask xs i := by
  have e : Fits (s := s) (Ask xs) Code.free [] := by intro i A h; simp at h
  exact consume xs 0 (fun i a => by rw [Nat.zero_add]; exact a) (sound other d e)

/-- An intersection tree is finite and nonempty. -/
inductive Tests (s : Sys) where
  | row (xs : Row s)
  | both (a b : Tests s)

def target : Tests s → Ty s
  | .row xs => chain xs
  | .both a b => meet (target a) (target b)

def common : Tests s → Nat → Prop
  | .row xs, i => Ask xs i
  | .both a b, i => common a i ∧ common b i

def width : Tests s → Nat
  | .row xs => xs.length
  | .both a b => max (width a) (width b)

theorem forced (other : s ≠ HR) {m} (t : Tests s) (d : Has [] m (target t)) :
    ∃ i, Runs (pack Code.free m) (labels 0) i ∧ common t i := by
  induction t with
  | row xs => exact observed other xs d
  | both a b f g =>
    obtain ⟨i,r,u⟩ := f (.sub d .left)
    obtain ⟨j,q,v⟩ := g (.sub d .right)
    cases unique r q
    exact ⟨i,r,u,v⟩

def bind : Nat → Tm → Tm
  | 0, m => m
  | n+1, m => .lam (bind n m)

theorem absorb (other : s ≠ HR) :
    ∃ A : Ty s, Sub (arr A w) w := by
  cases s with
  | HL => exact ⟨_,.hlIn (by intro e; cases e) (.inl rfl)⟩
  | HR => exact False.elim (other rfl)
  | Sc => exact ⟨top (s := Sc) trivial,.scIn (s := Sc) trivial (.inl rfl)⟩
  | CDZ => exact ⟨_,.hlIn (by intro e; cases e) (.inr rfl)⟩
  | DHM => exact ⟨top (s := DHM) trivial,.scIn (s := DHM) trivial (.inr rfl)⟩

theorem padding (other : s ≠ HR) (Γ : List (Ty s)) (n i : Nat)
    (v : Γ[i]? = some w) : Has Γ (bind n (.var (i+n))) w := by
  induction n generalizing Γ i with
  | zero => exact .var v
  | succ n ih =>
    obtain ⟨A,h⟩ := absorb other
    rw [show i + (n+1) = i+1+n by omega]
    exact .sub (.lam (ih (A :: Γ) (i+1) v)) h

theorem keep (other : s ≠ HR) (xs : Row s) (Γ : List (Ty s)) (n i : Nat)
    (v : Γ[i]? = some w) (len : xs.length ≤ n) :
    Has Γ (bind n (.var (i+n))) (chain xs) := by
  induction xs generalizing Γ n i with
  | nil => exact padding other Γ n i v
  | cons a xs ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ len)
    | succ n =>
      rw [show i + (n+1) = i+1+n by omega]
      exact .lam (ih (domain a :: Γ) n (i+1) v (Nat.le_of_succ_le_succ len))

theorem project (other : s ≠ HR) (xs : Row s) (n i : Nat) (Γ : List (Ty s))
    (len : xs.length ≤ n) (h : Ask xs i) :
    Has Γ (bind n (.var (n-(i+1)))) (chain xs) ∧ i < n := by
  induction xs generalizing Γ n i with
  | nil => exact False.elim h
  | cons a xs ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ len)
    | succ n =>
      have k := Nat.le_of_succ_le_succ len
      cases i with
      | zero =>
        change a = .strict at h
        cases h
        rw [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        have g := keep other xs (w :: Γ) n 0 rfl k
        rw [Nat.zero_add] at g
        exact ⟨.lam g,Nat.zero_lt_succ _⟩
      | succ i =>
        obtain ⟨g,p⟩ := ih n i (domain a :: Γ) k h
        rw [Nat.succ_sub_succ_eq_sub]
        exact ⟨.lam g,Nat.succ_lt_succ p⟩

theorem build (other : s ≠ HR) (t : Tests s) (n i : Nat) (len : width t ≤ n)
    (h : common t i) : Has [] (bind n (.var (n-(i+1)))) (target t) ∧ i < n := by
  induction t with
  | row xs => exact project other xs n i [] len h
  | both a b f g =>
    obtain ⟨u,p⟩ := f (Nat.le_trans (Nat.le_max_left _ _) len) h.1
    exact ⟨.both u (g (Nat.le_trans (Nat.le_max_right _ _) len) h.2).1,p⟩

theorem bound_scope (n j k : Nat) (h : j < k+n) : Scoped k (bind n (.var j)) := by
  induction n generalizing k with
  | zero => exact h
  | succ n ih => exact ih (k+1) (by omega)

theorem criterion (other : s ≠ HR) (t : Tests s) :
    Inhab (target t) ↔ ∃ i, i < width t ∧ common t i := by
  constructor
  · rintro ⟨m,_,d⟩
    obtain ⟨i,_,h⟩ := forced other t d
    exact ⟨i,(build other t _ i (Nat.le_refl _) h).2,h⟩
  · rintro ⟨i,p,h⟩
    exact ⟨_,bound_scope (width t) (width t-(i+1)) 0 (by omega),
           (build other t _ i (Nat.le_refl _) h).1⟩

def bit : Row s → Nat → Bool
  | [], _ => false
  | .strict :: _, 0 => true
  | .phi _ :: _, 0 | .top _ :: _, 0 => false
  | _ :: xs, i+1 => bit xs i

def column : Tests s → Nat → Bool
  | .row xs, i => bit xs i
  | .both a b, i => column a i && column b i

def check (t : Tests s) : Bool := (List.range (width t)).any (column t)

theorem bit_spec (xs : Row s) (i : Nat) : bit xs i = true ↔ Ask xs i := by
  induction xs generalizing i with
  | nil => simp [bit,Ask]
  | cons a xs ih =>
    cases i with
    | zero => cases a <;> simp [bit,Ask]
    | succ i => cases a <;> exact ih i

theorem column_spec (t : Tests s) (i : Nat) : column t i = true ↔ common t i := by
  induction t with
  | row xs => exact bit_spec xs i
  | both a b f g => simp only [column,Bool.and_eq_true,f,g,common]

theorem decide_tests (other : s ≠ HR) (t : Tests s) :
    check t = true ↔ Inhab (target t) := by
  rw [criterion other]
  simp only [check,List.any_eq_true,List.mem_range,column_spec]

open Slot (strict)
def triple (u : Slot s) : Tests s :=
  .both (.row [u,strict,strict]) (.both (.row [strict,u,strict]) (.row [strict,strict,u]))

theorem three_fail (other : s ≠ HR) (u : Slot s) (h : u ≠ strict) :
    ¬ Inhab (target (triple u)) := by
  rw [← decide_tests other]
  cases u with
  | strict => exact False.elim (h rfl)
  | phi _ | top _ => intro e; contradiction

example : check (s := Sc) (.row []) = false := rfl
example : check (s := CDZ) (.both (.row [strict]) (.row [strict,.top trivial])) = true := rfl
example : check (s := HL) (triple (.phi (by intro e; cases e))) = false := rfl

end FrontierResearch.Stacks
