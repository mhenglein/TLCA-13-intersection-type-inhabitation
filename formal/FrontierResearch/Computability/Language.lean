import FrontierResearch.Computability.Horn
import FrontierResearch.Family.Assignment

namespace FrontierResearch.Computability.Horn
open Family.Closure NatDyad

/- Outside the reflexive case we have a closed false sentence.
   The final double negation handles the reflexive case separately. -/
def bot : NatDyad := .all (.rel 0 0)
def both (a b : NatDyad) : NatDyad := .imp (.imp a (.imp b bot)) bot
def someV (a : NatDyad) : NatDyad := .imp (.all (.imp a bot)) bot
def every (n : Nat) (a : NatDyad) : NatDyad := Nat.repeat NatDyad.all n a

def each {α : Type} (l : List α) (f : α → NatDyad) : NatDyad :=
  l.foldr (fun x b => both (f x) b) (.imp bot bot)

variable {V : Type} {R : V → V → Prop} (h : ¬ ∀ x, R x x)

theorem bot_iff (R : V → V → Prop) (ρ) : sat R ρ bot ↔ ∀ x, R x x := Iff.rfl

include h in
theorem both_iff (ρ) (a b) :
    sat R ρ (both a b) ↔ sat R ρ a ∧ sat R ρ b := by
  simp only [both,sat,bot,push]
  change ((sat R ρ a → sat R ρ b → ∀ x, R x x) → ∀ x, R x x) ↔ _
  simp [h]

include h in
theorem some_iff (ρ) (a) : sat R ρ (someV a) ↔ ∃ x, sat R (push x ρ) a := by
  change ((∀ x, sat R (push x ρ) a → ∀ z, R z z) → ∀ z, R z z) ↔ _
  simp [h]

include h in
theorem each_iff {α : Type} (ρ) (l : List α) (f : α → NatDyad) :
    sat R ρ (each l f) ↔ ∀ x ∈ l, sat R ρ (f x) := by
  induction l with
  | nil => simp [each,sat]
  | cons a l ih =>
    change sat R ρ (both (f a) (each l f)) ↔ _
    rw [both_iff h,ih,List.forall_mem_cons]

/- The same five free parameters are read above the intervening binders. -/
abbrev Tags (V : Type) := Nat → V
def shift (ρ : Nat → V) (k : Nat) : Tags V := fun i => ρ (i+k)
def vars (ρ : Nat → V) (k : Nat) := fun i : Fin 8 => ρ (i.val+k)

/-- The left and right helpers both point to a marker and their child. -/
def Link (R : V → V → Prop) (t : Tags V) (a b z : V) :=
  ∃ l r, R z l ∧ R l (t 2) ∧ R l a ∧ R z r ∧ R r (t 3) ∧ R r b

def linkF (k a b z : Nat) : NatDyad :=
  someV (someV (both (.rel (z+2) 1)
    (both (.rel 1 (2+k+2)) (both (.rel 1 (a+2)) (both (.rel (z+2) 0)
      (both (.rel 0 (3+k+2)) (.rel 0 (b+2))))))))

include h in
theorem link_iff (ρ) (k a b z) :
    sat R ρ (linkF k a b z) ↔ Link R (shift ρ k) (ρ a) (ρ b) (ρ z) := by
  simp only [linkF,some_iff h,both_iff h,sat]
  rfl

def Rep (R : V → V → Prop) (t : Tags V) (σ : Fin 8 → V) : Pat → V → Prop
  | .var i, z => R z (t 0) ∧ R (σ i) z
  | .tip, z => R z (t 0) ∧ R z (t 1)
  | .br p q, z => R z (t 0) ∧
      ∃ x y, Link R t x y z ∧ Rep R t σ p x ∧ Rep R t σ q y

def patternF (k z : Nat) : Pat → NatDyad
  | .var i => both (.rel z (0+8+k)) (.rel (i.val+k) z)
  | .tip => both (.rel z (0+8+k)) (.rel z (1+8+k))
  | .br p q => both (.rel z (0+8+k)) (someV (someV
      (both (linkF (8+k+2) 1 0 (z+2)) (both (patternF (k+2) 1 p) (patternF (k+2) 0 q)))))

include h in
theorem pattern_iff (ρ) (k z : Nat) (p : Pat) :
    sat R ρ (patternF k z p) ↔ Rep R (shift ρ (8+k)) (vars ρ k) p (ρ z) := by
  induction p generalizing ρ k z with
  | var | tip =>
    simp only [patternF,both_iff h,sat,Rep,vars,shift,Nat.add_assoc]
  | br p q ip iq =>
    simp only [patternF,both_iff h,some_iff h,link_iff h,ip,iq,sat,Rep,
      show ∀ (ρ : Nat → V) a b k, shift (push b (push a ρ)) (k+2) = shift ρ k from
        fun ρ a b k => by funext i; rfl,
      show ∀ (ρ : Nat → V) a b k, vars (push b (push a ρ)) (k+2) = vars ρ k from
        fun ρ a b k => by funext i; rfl]
    simp only [shift,Nat.add_assoc]
    rfl

theorem eight (R : V → V → Prop) (ρ : Nat → V) (a : NatDyad)
    (P : Tags V → (Fin 8 → V) → Prop)
    (e : ∀ τ, sat R τ a ↔ P (shift τ 8) (vars τ 0)) :
    sat R ρ (every 8 a) ↔ ∀ σ, P ρ σ := by
  constructor
  · intro q σ
    have r := (e _).mp (q (σ 7) (σ 6) (σ 5) (σ 4) (σ 3) (σ 2) (σ 1) (σ 0))
    have eq : vars (push (σ 0) (push (σ 1) (push (σ 2) (push (σ 3)
        (push (σ 4) (push (σ 5) (push (σ 6) (push (σ 7) ρ)))))))) 0 = σ := by
      funext i
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    rw [eq] at r
    exact r
  · intro q x y z u v w s t
    apply (e _).mpr
    exact q _

def Possible (R : V → V → Prop) (t : Tags V) (σ : Fin 8 → V) (p : Pat) :=
  ∃ z, Rep R t σ p z ∧ R z (t 4)

def premise (p : Pat) : NatDyad := someV (both (patternF 1 0 p) (.rel 0 13))
def conclusion (p : Pat) : NatDyad := .all (.imp (patternF 1 0 p) (.rel 0 13))

include h in
theorem premise_iff (ρ) (p) :
    sat R ρ (premise p) ↔ Possible R (shift ρ 8) (vars ρ 0) p := by
  simp only [premise,some_iff h,both_iff h,pattern_iff h,sat]
  rfl

include h in
theorem conclusion_iff (ρ) (p) :
    sat R ρ (conclusion p) ↔
      ∀ z, Rep R (shift ρ 8) (vars ρ 0) p z → R z (ρ 12) := by
  simp only [conclusion,sat,pattern_iff h]
  rfl

def Clause (R : V → V → Prop) (t : Tags V) (r : Rule) :=
  ∀ σ : Fin 8 → V, (∀ i, R (σ i) (t 0)) → (∀ p ∈ r.pre, Possible R t σ p) →
    ∀ z, Rep R t σ r.post z → R z (t 4)

def clauseF (r : Rule) : NatDyad :=
  every 8 (.imp (each (List.finRange 8) (fun i => .rel i.val 8))
    (.imp (each r.pre premise) (conclusion r.post)))

include h in
theorem clause_iff (ρ) (r) : sat R ρ (clauseF r) ↔ Clause R ρ r := by
  unfold clauseF
  apply eight R ρ _ (fun t σ =>
    (∀ i, R (σ i) (t 0)) → (∀ p ∈ r.pre, Possible R t σ p) →
      ∀ z, Rep R t σ r.post z → R z (t 4))
  intro τ
  simp only [sat,each_iff h,List.mem_finRange,true_implies,premise_iff h,conclusion_iff h]
  rfl

def Base (R : V → V → Prop) (t : Tags V) :=
  (∃ x, R x (t 0) ∧ R x (t 1)) ∧
  (∀ x, R x (t 0) → R x x) ∧
  (∀ x y, R x (t 0) → R y (t 0) → ∃ z, R z (t 0) ∧ Link R t x y z)

def baseF : NatDyad :=
  both (someV (both (.rel 0 1) (.rel 0 2)))
    (both (.all (.imp (.rel 0 1) (.rel 0 0)))
      (.all (.all (.imp (.rel 1 2) (.imp (.rel 0 2)
        (someV (both (.rel 0 3) (linkF 3 2 1 0))))))))

include h in
theorem base_iff (ρ) : sat R ρ baseF ↔ Base R ρ := by
  simp only [baseF,both_iff h,some_iff h,link_iff h,sat]
  rfl

def theory := both baseF (each rules clauseF)
def goalF (p : Pat) := every 8 (premise p)
def formula (x : Tree) : NatDyad := .imp (.imp (.imp theory (goalF (query x))) bot) bot

include h in
theorem formula_iff (ρ) (x) :
    sat R ρ (formula x) ↔
      (Base R ρ ∧ ∀ r ∈ rules, Clause R ρ r) → ∀ σ, Possible R ρ σ (query x) := by
  have g := eight R ρ (premise (query x)) (fun t σ => Possible R t σ (query x))
    (fun τ => premise_iff h τ _)
  simp only [formula,theory,goalF,sat,both_iff h,base_iff h,each_iff h,clause_iff h,g,bot_iff,h]
  simp

end FrontierResearch.Computability.Horn
