import FrontierResearch.Boolean.Paths

namespace FrontierResearch.Boolean
open Rules Ty Sys

/-- Count even the input positions of arrows with unrestricted result. -/
def arity : S → Nat
  | arr _ B => arity B + 1
  | meet A B => max (arity A) (arity B)
  | _ => 0

def extend : Nat → Path → List S → List S
  | 0, _, Γ => Γ
  | n+1, p, Γ => extend n p.tail (slot p 0 :: Γ)

def bind : Nat → Tm → Tm
  | 0, m => m
  | n+1, m => .lam (bind n m)

theorem bound_scope {m n d} (h : Scoped (d+n) m) : Scoped d (bind n m) := by
  induction n generalizing d with
  | zero => exact h
  | succ n ih =>
    apply ih (d := d+1)
    rwa [show d+1+n = d+(n+1) by omega]

theorem extend_len (n : Nat) (p : Path) (Γ) :
    (extend n p Γ).length = Γ.length + n := by
  induction n generalizing p Γ with
  | zero => rfl
  | succ n ih => rw [extend,ih,List.length_cons]; omega

theorem old (n : Nat) (p : Path) (Γ) (i) :
    slot (extend n p Γ) (i+n) = slot Γ i := by
  induction n generalizing p Γ i with
  | zero => rfl
  | succ n ih =>
    rw [extend,show i+(n+1) = i+1+n by omega,ih,later_slot]

theorem fresh (n : Nat) (p : Path) (Γ) (i) (h : i < n) :
    slot (extend n p Γ) (n-(i+1)) = slot p i := by
  induction n generalizing p Γ i with
  | zero => omega
  | succ n ih =>
    rw [extend]
    cases i with
    | zero =>
      rw [show n+1-(0+1) = 0+n by omega,old,first_slot]
    | succ i =>
      rw [show n+1-(i+1+1) = n-(i+1) by omega,ih _ _ _ (by omega)]
      cases p <;> simp

theorem long_slot {p : Path} {i} (h : p.length ≤ i) : slot p i = T := by
  simp [slot,List.getElem?_eq_none h]

theorem path_length {p : Path} {A} (h : p ∈ paths A) : p.length ≤ arity A := by
  induction A generalizing p with
  | w => simp [paths] at h; subst p; exact Nat.zero_le _
  | top _ | phi _ => simp [paths] at h
  | arr a b _ j =>
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact Nat.succ_le_succ (j hq)
  | meet a b i j =>
    rcases List.mem_append.mp h with u | v
    · exact Nat.le_trans (i u) (Nat.le_max_left ..)
    · exact Nat.le_trans (j v) (Nat.le_max_right ..)

theorem close_w {Γ m n} (f : Has (extend n [] Γ) m w) :
    Has Γ (bind n m) w := by
  induction n generalizing Γ with
  | zero => exact f
  | succ n ih =>
    exact .sub (.lam (ih (Γ := T :: Γ) f)) (.scIn (show Universal Sc from trivial) (.inl rfl))

theorem close_paths {A : S} {Γ m n} (l : arity A ≤ n)
    (f : ∀ p ∈ paths A, Has (extend n p Γ) m w) : Has Γ (bind n m) A := by
  induction A generalizing Γ n with
  | w => exact close_w (f [] (by simp [paths]))
  | top u => exact .any u
  | phi p => exact False.elim (p rfl)
  | meet a b i j =>
    exact .both (i (Nat.le_trans (Nat.le_max_left ..) l)
      (fun p h => f p (List.mem_append_left _ h)))
      (j (Nat.le_trans (Nat.le_max_right ..) l)
      (fun p h => f p (List.mem_append_right _ h)))
  | arr a b _ j =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ l)
    | succ n =>
      exact .lam (j (Nat.le_of_succ_le_succ l) (fun p h =>
        f (a :: p) (List.mem_map.mpr ⟨p,h,rfl⟩)))

def spine : Nat → Tm → (Nat → Tm) → Tm
  | 0, m, _ => m
  | n+1, m, a => spine n (.app m (a 0)) (fun k => a (k+1))

theorem spine_scope {d m a} (n : Nat) (h : Scoped d m) (s : ∀ k, Scoped d (a k)) :
    Scoped d (spine n m a) := by
  induction n generalizing m a with
  | zero => exact h
  | succ n i => exact i ⟨h,s 0⟩ (fun k => s (k+1))

def chain : Path → S
  | [] => w
  | A :: p => arr A (chain p)

theorem to_chain {A p} (h : p ∈ paths A) : Sub A (chain p) := by
  induction A generalizing p with
  | w => simp [paths] at h; subst p; exact .refl
  | top _ | phi _ => simp [paths] at h
  | arr a b _ j =>
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp h
    exact .variance .refl (j m)
  | meet a b i j =>
    rcases List.mem_append.mp h with u | v
    · exact .trans .left (i u)
    · exact .trans .right (j v)

theorem apply_spine {Γ m n} {p : Path} {a : Nat → Tm}
    (f : Has Γ m (chain p)) (h : p.length ≤ n) (d : ∀ k, Has Γ (a k) (slot p k)) :
    Has Γ (spine n m a) w := by
  induction n generalizing m a p with
  | zero =>
    have q : p = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
    subst p; exact f
  | succ n i =>
    rw [spine]
    cases p with
    | nil =>
      have g : Has Γ m (arr T w) :=
        .sub f (.scOut (show Universal Sc from trivial) (.inl rfl))
      exact i (p := []) (.app g (d 0)) (Nat.zero_le n)
        (fun k => by simpa only [empty_slot] using d (k+1))
    | cons x p =>
      exact i (p := p) (.app f (d 0)) (Nat.le_of_succ_le_succ h) (fun k => d (k+1))

end FrontierResearch.Boolean
