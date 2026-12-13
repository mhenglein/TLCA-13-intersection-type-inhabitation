import FrontierResearch.Regular

namespace FrontierResearch.TwoNames
open Recursive.Syntax

def a := Ty.atom 0
def b := Ty.atom 1
def aBody := Ty.meet (.arr b a) (.arr a a)
def bBody := Ty.arr a b

def equations : Equations := [(a,aBody),(b,bBody)]

def table : Regular.Table 2 where
  body
    | 0 => aBody
    | 1 => bBody
    | i+2 => .atom (i+2)
  old := by
    intro i h
    match i with
    | 0 => exact ⟨⟨Nat.lt_succ_self 1,Nat.zero_lt_succ 1⟩,⟨Nat.zero_lt_succ 1,Nat.zero_lt_succ 1⟩⟩
    | 1 => exact ⟨Nat.zero_lt_succ 1,Nat.lt_succ_self 1⟩
    | i+2 => omega
  guarded := by
    intro i j h e
    match i with
    | 0 => cases e
    | 1 => cases e
    | i+2 => omega

abbrev H := Rules.Ty .HL

def read : Ty → H
  | .atom 0 => .w
  | .atom (_+1) => .phi (by intro h; cases h)
  | .arr X Y => .arr (read X) (read Y)
  | .meet X Y => .meet (read X) (read Y)

def Same (X Y : Ty) : Prop :=
  Rules.Sub (read X) (read Y) ∧ Rules.Sub (read Y) (read X)

theorem first_law : Same a aBody := by
  have p : Rules.Sys.HL ≠ .Sc := by intro h; cases h
  have e : Rules.Sub (read a) (read (.arr b a)) := .hlOut p (.inl rfl)
  exact ⟨.pair e (.trans e (.variance (.wPhi p) .refl)),
    .trans .left (.hlIn p (.inl rfl))⟩

theorem second_law : Same b bBody := by
  have p : Rules.Sys.HL ≠ .Sc := by intro h; cases h
  exact ⟨.phiOut p,.phiIn p⟩

theorem congruent {E : Equations} (h : ∀ X Y, (X,Y) ∈ E → Same X Y)
    {X Y : Ty} (d : Eqv E X Y) : Same X Y := by
  induction d with
  | given e => exact h _ _ e
  | refl => exact ⟨.refl,.refl⟩
  | symm _ i => exact i.symm
  | trans _ _ i j => exact ⟨.trans i.1 j.1,.trans j.2 i.2⟩
  | arr _ _ i j => exact ⟨.variance i.2 j.1,.variance i.1 j.2⟩
  | meet _ _ i j =>
    exact ⟨.pair (.trans .left i.1) (.trans .right j.1),
           .pair (.trans .left i.2) (.trans .right j.2)⟩

theorem ground {X Y : Ty} (d : Eqv equations X Y) : Same X Y := by
  apply congruent _ d
  intro A B e
  simp only [equations,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at e
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact first_law
  · exact second_law

abbrev tree := Regular.TreeEq table
abbrev root := Regular.expose table

theorem expose_once (X : Ty) : Eqv equations X (root X) := by
  match X with
  | .atom 0 => exact .given (by change (a,aBody) ∈ equations; simp [equations])
  | .atom 1 => exact .given (by change (b,bBody) ∈ equations; simp [equations])
  | .atom (i+2) =>
    simp only [root,Regular.expose,if_neg (show ¬ i+2 < 2 by omega)]
    exact .refl
  | .arr _ _ | .meet _ _ => exact .refl

theorem atom_eq {i j} (e : tree (.atom i) (.atom j)) : i = j := by
  have t := Regular.unfold_eq e
  match i,j with
  | 0,0 | 1,1 => rfl
  | 0,1 | 1,0 => cases t
  | 0,j+2 | 1,j+2 | i+2,0 | i+2,1 | i+2,j+2 =>
    simp [Regular.expose,table,aBody,bBody] at t
    cases t <;> rfl

def weight : Ty → Nat
  | .atom _ => 0
  | .arr X Y => 1 + weight X + weight Y
  | .meet X Y => 2 + weight X + weight Y

theorem pieces {X Y Z : Ty} (e : root X = .arr Y Z) :
    weight Y ≤ weight X ∧ weight Z ≤ weight X ∧
    ((∃ i, X = .atom i) ∨ (weight Y < weight X ∧ weight Z < weight X)) := by
  match X with
  | .atom 0 => cases e
  | .atom 1 => cases e; exact ⟨.refl,.refl,.inl ⟨1,rfl⟩⟩
  | .atom (i+2) => simp [root,Regular.expose,show ¬ i+2 < 2 by omega] at e
  | .meet _ _ => cases e
  | .arr _ _ =>
    cases e
    simp only [weight]
    omega

theorem meet_weight {X Y Z : Ty} (e : root X = .meet Y Z) :
    (weight Y + 2 ≤ weight X ∧ weight Z + 2 ≤ weight X) ∨
    ((∃ i, X = .atom i) ∧ weight Y ≤ 1 ∧ weight Z ≤ 1) := by
  match X with
  | .atom 0 => cases e; exact .inr ⟨⟨0,rfl⟩,.refl,.refl⟩
  | .atom 1 => cases e
  | .atom (i+2) => simp [root,Regular.expose,show ¬ i+2 < 2 by omega] at e
  | .arr _ _ => cases e
  | .meet _ _ =>
    cases e
    left; simp only [weight]; omega

/-- For this table an unfolding comparison can be completed with finitely
    many congruence steps. A meet costs more than its new arrow children. -/
theorem tree_ground {A B} (h : tree A B) : Eqv equations A B := by
  suffices ∀ n X Y, weight X + weight Y ≤ n → tree X Y → Eqv equations X Y by
    exact this _ _ _ (Nat.le_refl _) h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro X Y size d
    by_cases both : (∃ i, X = .atom i) ∧ (∃ j, Y = .atom j)
    · obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := both
      rw [atom_eq d]
      exact .refl
    apply Eqv.trans (expose_once X)
    refine Eqv.trans ?_ (.symm (expose_once Y))
    have t : Regular.Layer tree (root X) (root Y) := Regular.unfold_eq d
    generalize ex : root X = U at t ⊢
    generalize ey : root Y = V at t ⊢
    cases t with
    | leaf _ => exact .refl
    | @arr P R Q S pr qs =>
      obtain ⟨a,b,c⟩ := pieces ex
      obtain ⟨f,g,l⟩ := pieces ey
      have sm : weight P + weight R < n ∧ weight Q + weight S < n := by
        rcases c with c | c <;> rcases l with l | l
        · exact False.elim (both ⟨c,l⟩)
        all_goals omega
      exact .arr (ih _ sm.1 _ _ (Nat.le_refl _) pr) (ih _ sm.2 _ _ (Nat.le_refl _) qs)
    | @meet P R Q S pr qs =>
      have sm : weight P + weight R < n ∧ weight Q + weight S < n := by
        rcases meet_weight ex with a | a <;> rcases meet_weight ey with b | b
        · omega
        · omega
        · omega
        · exact False.elim (both ⟨a.1,b.1⟩)
      exact .meet (ih _ sm.1 _ _ (Nat.le_refl _) pr) (ih _ sm.2 _ _ (Nat.le_refl _) qs)

theorem tree_sound {X Y} (h : tree X Y) : Same X Y := ground (tree_ground h)

theorem distinct : ¬ tree a b := fun h => Nat.zero_ne_one (atom_eq h)

end FrontierResearch.TwoNames
