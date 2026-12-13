import FrontierResearch.Family.Paths
import FrontierResearch.Family.Sets

namespace FrontierResearch.Family
open Rules Sys Ty

variable {s : Sys} {I : Type} (z : Kit s) (g : Game I)

/-- Simultaneous test, indexed by an upper bound on the nesting of inputs. -/
def Check : Nat → (I → Ty s) → Prop
  | 0, A => ∀ p : I → Path s, (∀ i, Offers z (A i) (p i)) → g.ok (fun i => (p i).low)
  | n+1, A => ∀ p : I → Path s, (∀ i, Offers z (A i) (p i)) →
      (∀ k, Check n (fun i => (p i).slot k)) → g.ok (fun i => (p i).low)

variable {z g} {A B : I → Ty s} {n : Nat}

theorem first (h : Check z g 0 A) : Check z g n A := by
  cases n with
  | zero => exact h
  | succ n => exact fun p e _ => h p e

theorem padded {p : I → Path s} (e : ∀ i, Offers z (A i) (p i))
    (r : ∀ i, rank (A i) ≤ 0) (bad : ¬ g.ok (fun i => (p i).low)) (k : Nat) :
    Check z g 0 (fun i => (p i).slot k) := by
  intro q h
  apply g.down _ ((g.dual _).mpr bad)
  intro i a b
  have u : Offers z ((p i).slot k) (q i) := h i
  rcases zeroSlots (r i) (e i) with v | v
  · rw [v] at u
    change Offers z z.U (q i) at u
    rcases z.noLow with t | ⟨_,t⟩ <;> rw [t] at u
    · rw [show q i = fixed w False from u] at a
      exact a
    · cases u
  · rw [v] at b
    exact b

theorem stable (r : ∀ i, rank (A i) ≤ n) : Check z g n A ↔ Check z g (n+1) A := by
  induction n generalizing A with
  | zero =>
    refine ⟨first,?_⟩
    intro f p e
    exact Classical.byContradiction (fun b => b (f p e (padded e r b)))
  | succ n ih =>
    constructor
    · intro f p e h
      exact f p e (fun k => (ih (fun i => smaller (r i) (e i) k)).mpr (h k))
    · intro f p e h
      exact f p e (fun k => (ih (fun i => smaller (r i) (e i) k)).mp (h k))

theorem monotone (u : ∀ i, Sub (A i) (B i)) (a : Check z g n A) :
    Check z g n B := by
  induction n generalizing A B with
  | zero =>
    intro p e
    obtain ⟨q,h⟩ := Classical.axiomOfChoice fun i => project (u i) (e i)
    exact g.down (fun i => (h i).2.1) (a q (fun i => (h i).1))
  | succ n ih =>
    intro p e k
    obtain ⟨q,h⟩ := Classical.axiomOfChoice fun i => project (u i) (e i)
    exact g.down (fun i => (h i).2.1)
      (a q (fun i => (h i).1) (fun j => ih (fun i => (h i).2.2 j) (k j)))

theorem arrow :
    Check z g (n+1) (fun i => arr (A i) (B i)) ↔
    (Check z g n A → Check z g (n+1) B) := by
  constructor
  · intro f a p e k
    apply f (fun i => (p i).push (A i)) (fun i => ⟨p i,e i,rfl⟩)
    intro j
    cases j with
    | zero => exact a
    | succ j => exact k j
  · intro f p e k
    obtain ⟨q,h⟩ := Classical.axiomOfChoice fun i =>
      show ∃ t, Offers z (B i) t ∧ p i = t.push (A i) from e i
    have eq := funext (fun i => (h i).2)
    rw [eq] at k ⊢
    exact f (k 0) q (fun i => (h i).1) (fun j => k (j+1))

theorem meetTest :
    Check z g n (fun i => meet (A i) (B i)) ↔
    ∀ f : I → Bool, Check z g n (fun i => if f i then A i else B i) := by
  constructor
  · intro h f
    apply monotone _ h
    intro i
    cases e : f i <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact .right
    · exact .left
  · intro h
    have pick : ∀ p : I → Path s, (∀ i, Offers z (meet (A i) (B i)) (p i)) →
        ∃ f : I → Bool, ∀ i, Offers z (if f i then A i else B i) (p i) := by
      intro p e
      refine Classical.axiomOfChoice (r := fun i (b : Bool) => Offers z (if b then A i else B i) (p i)) ?_
      intro i
      rcases e i with a | b
      · exact ⟨true,a⟩
      · exact ⟨false,b⟩
    cases n with
    | zero =>
      intro p e
      obtain ⟨f,a⟩ := pick p e
      exact h f p a
    | succ n =>
      intro p e
      obtain ⟨f,a⟩ := pick p e
      exact h f p a

theorem atoms (f : I → Bool) :
    Check z g n (fun i => if f i then w else phi z.p) ↔ g.ok (fun i => f i = true) := by
  have base : Check z g 0 (fun i => if f i then w else phi z.p) ↔
      g.ok (fun i => f i = true) := by
    constructor
    · intro h
      let p := fun i => if f i then fixed z.U True else fixed w False
      apply g.down (Y := fun i => (p i).low)
      · intro i a
        simp only [p,a,↓reduceIte]
        exact True.intro
      · apply h
        intro i; cases e : f i <;> simp [e,p,Offers]
    · intro h p e
      apply g.down _ h
      intro i a
      have q : Offers z (if f i then w else phi z.p) (p i) := e i
      cases b : f i with
      | true => rfl
      | false =>
        rw [b] at q
        rw [show p i = fixed w False from q] at a
        cases a
  induction n with
  | zero => exact base
  | succ n ih =>
    apply Iff.trans _ ih
    apply Iff.symm
    apply stable
    intro i; split <;> exact Nat.zero_le _

theorem low_false (z : Kit s) (g : Game I) (n : Nat) :
    ¬ Check z g n (fun _ => w) :=
  fun h => g.reject ((atoms (z := z) (n := n) (g := g) (fun _ => true)).mp h |>
    g.down (fun _ _ => rfl))

end FrontierResearch.Family
