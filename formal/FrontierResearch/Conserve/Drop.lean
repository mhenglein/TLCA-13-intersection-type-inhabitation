import FrontierResearch.Recursive.Machine
import FrontierResearch.Transfer

namespace FrontierResearch.Conserve
open Rules Sys Ty Recursive.Machine

abbrev H := Ty HL
abbrev Ctx := List H

/-- Remove free level k, leaving the newer binders in order. -/
inductive Drop (k : Nat) : Code → Code → Prop where
  | low : i < k → Drop k (.free i) (.free i)
  | high : k ≤ i → Drop k (.free (i+1)) (.free i)
  | app : Drop k f g → Drop k x y → Drop k (.app f x) (.app g y)
  | lam : (∀ i, Drop k (ρ i) (σ i)) → Drop k (.funC m ρ) (.funC m σ)

inductive Safe (k : Nat) : Code → Prop where
  | free : i < k → Safe k (.free i)
  | app : Safe k f → Safe k x → Safe k (.app f x)
  | lam : (∀ i, Safe k (ρ i)) → Safe k (.funC m ρ)

variable {k l : Nat} {c d e : Code} {ρ σ : Env} {m n : Tm}

theorem Safe.more (h : Safe k c) (b : k ≤ l) : Safe l c := by
  induction h with
  | free r => exact .free (Nat.lt_of_lt_of_le r b)
  | app _ _ i j => exact .app i j
  | lam _ f => exact .lam f

theorem Safe.drop (h : Safe k c) : Drop k c c := by
  induction h with
  | free r => exact .low r
  | app _ _ i j => exact .app i j
  | lam _ f => exact .lam f

theorem safePack (r : ∀ i, Safe k (ρ i)) (m : Tm) : Safe k (pack ρ m) := by
  induction m with
  | var i => exact r i
  | lam => exact .lam r
  | app _ _ i j => exact .app i j

theorem Safe.step (u : Step c d) (r : Safe k c) : Safe k d := by
  induction u with
  | beta =>
    cases r with
    | app f x =>
      cases f with
      | lam v => exact safePack (fun i => by cases i; exact x; exact v _) _
  | op _ h => cases r with | app f x => exact .app (h f) x

theorem dropPack (r : ∀ i, Drop k (ρ i) (σ i)) (m : Tm) :
    Drop k (pack ρ m) (pack σ m) := by
  induction m with
  | var i => exact r i
  | lam => exact .lam r
  | app _ _ i j => exact .app i j

theorem Drop.step (u : Step c d) (r : Drop k c e) :
    ∃ g, Step e g ∧ Drop k d g := by
  induction u generalizing e with
  | beta =>
    cases r with
    | app f x =>
      cases f with
      | lam v => exact ⟨_,.beta,dropPack (fun i => by cases i; exact x; exact v _) _⟩
  | op _ h =>
    cases r with
    | app f x =>
      obtain ⟨g,s,t⟩ := h f
      exact ⟨_,.op s,.app t x⟩

theorem Drop.neutral (h : Neu c) (r : Drop k c d) : Neu d := by
  induction h generalizing d with
  | free => cases r <;> exact .free
  | app _ i => cases r with | app f _ => exact .app (i f)

/-- The corresponding removal on de Bruijn indices under l binders. -/
inductive Lower : Nat → Tm → Tm → Prop where
  | low : i < depth → Lower depth (.var i) (.var i)
  | high : depth ≤ i → Lower depth (.var (i+1)) (.var i)
  | app : Lower depth a x → Lower depth b y → Lower depth (.app a b) (.app x y)
  | lam : Lower (depth+1) a b → Lower depth (.lam a) (.lam b)

theorem lowerRead {L : Nat} (r : Read L c m) (u : Drop k c d) (len : L = k+l+1) :
    ∃ n, Read (k+l) d n ∧ Lower l m n := by
  induction r generalizing l d with
  | @free i L f =>
    cases u with
    | low t =>
      refine ⟨_,.free (by omega),?_⟩
      have a : L - (i+1) = k+l-(i+1)+1 := by omega
      rw [a]
      exact .high (by omega)
    | @high i t =>
      refine ⟨_,.free (by omega),?_⟩
      have a : L - (i+1+1) = k+l-(i+1) := by omega
      rw [a]
      exact .low (by omega)
  | app h _ _ i j =>
    cases u with
    | app f x =>
      obtain ⟨_,a,p⟩ := i f len
      obtain ⟨_,b,q⟩ := j x len
      exact ⟨_,.app (Drop.neutral h f) a b,.app p q⟩
  | @lam L ρ body _ _ ih =>
    cases u with
    | @lam _ σ _ h =>
      have b : Drop k (.free L) (.free (k+l)) := by rw [len]; exact .high (by omega)
      have t : ∀ i, Drop k (push (.free L) ρ i) (push (.free (k+l)) σ i) := by
        intro i; cases i; exact b; exact h _
      obtain ⟨m,a,p⟩ := ih (l := l+1) (dropPack t body) (by omega)
      exact ⟨_,.lam a,.lam p⟩
  | step s _ ih =>
    obtain ⟨g,a,b⟩ := Drop.step s u
    obtain ⟨m,r,t⟩ := ih b len
    exact ⟨_,.step a r,t⟩

variable {Γ Δ : Ctx} {A B : H}

theorem lowerHas {Θ : Ctx} (t : Has Θ m B)
    (r : Lower Δ.length m n) (u : Θ = Δ ++ A :: Γ) : Has (Δ ++ Γ) n B := by
  induction t generalizing Δ n with
  | var v =>
    subst u
    cases r with
    | low h =>
      rw [List.getElem?_append_left h] at v
      exact .var (by rw [List.getElem?_append_left h]; exact v)
    | @high _ i h =>
      rw [List.getElem?_append_right (by omega), show i+1-Δ.length = (i-Δ.length)+1 by omega] at v
      exact .var (by rw [List.getElem?_append_right h]; exact v)
  | @lam X _ _ _ _ f =>
    cases r with
    | lam e => exact .lam (f (Δ := X :: Δ) e (by simp [u]))
  | app _ _ f g => cases r with | app a b => exact .app (f a u) (g b u)
  | both _ _ f g => exact .both (f r u) (g r u)
  | sub _ v f => exact .sub (f r u) v
  | any v => exact False.elim v

end FrontierResearch.Conserve
