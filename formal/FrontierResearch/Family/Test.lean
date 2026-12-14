import FrontierResearch.Family.Paths
import FrontierResearch.Family.Sets

namespace FrontierResearch.Family
open Rules Sys Ty

/-- Row choices are closed under pairing and ordinary functions.
    We use all functions for powersets and finite decision trees on streams. -/
structure Choices (I : Type) where
  mem : {D : Type} → (I → D) → Prop
  const : ∀ {D : Type} (d : D), mem (fun _ => d)
  map : ∀ {D E : Type} {x : I → D}, mem x → ∀ f : D → E, mem (fun i => f (x i))
  pair : ∀ {D E : Type} {x : I → D} {y : I → E}, mem x → mem y → mem (fun i => (x i, y i))

namespace Choices
variable {I D E : Type}

def free : Choices I where
  mem _ := True
  const _ := trivial
  map _ _ := trivial
  pair _ _ := trivial

theorem map₂ (c : Choices I) {F : Type} {x : I → D} {y : I → E}
    (a : c.mem x) (b : c.mem y) (f : D → E → F) : c.mem (fun i => f (x i) (y i)) :=
  c.map (c.pair a b) (fun u => f u.1 u.2)

/-- Choose once for each value of x. The default is used only outside its range. -/
theorem select (c : Choices I) {x : I → D} (a : c.mem x) (fallback : E) (R : D → E → Prop)
    (h : ∀ i, ∃ y, R (x i) y) : ∃ f : I → E, c.mem f ∧ ∀ i, R (x i) (f i) := by
  classical
  let pick := fun d => if e : ∃ y, R d y then e.choose else fallback
  refine ⟨_,c.map a pick,fun i => ?_⟩
  simp only [pick,dif_pos (h i)]
  exact (h i).choose_spec

end Choices

/-- In the rank-zero argument the complement is needed only if ω
    pads with φ. With Ω padding, a single low row blocks every choice.
    Keeping these conditions separate also gives a test specific to DHM. -/
structure Board {s : Sys} (z : Kit s) (I : Type) where
  moves : Choices I := .free
  ok : (I → Prop) → Prop
  down : ∀ {X Y : I → Prop}, (∀ i, X i → Y i) → ok Y → ok X
  empty : ok (fun _ => False)
  reject : ¬ ok (fun _ => True)
  flip : z.U = phi z.p → ∀ X : I → Prop, moves.mem X → ¬ ok X → ok (fun i => ¬ X i)

variable {s : Sys} {I : Type}

def Game.board (g : Game I) (z : Kit s) : Board z I where
  ok := g.ok
  down := g.down
  empty := g.down (fun _ h => False.elim h) ((g.dual _).mpr g.reject)
  reject := g.reject
  flip _ X _ := (g.dual X).mpr

namespace Board
variable (z : Kit s) (g : Board z I)

def ops := Ops.sets g.ok

/-- Simultaneous test, indexed by an upper bound on the nesting of inputs. -/
def Check : Nat → (I → Ty s) → Prop
  | 0, A => ∀ p : I → Path s, g.moves.mem p → (∀ i, Offers z (A i) (p i)) → g.ok (fun i => (p i).low)
  | n+1, A => ∀ p : I → Path s, g.moves.mem p → (∀ i, Offers z (A i) (p i)) →
      (∀ k, Check n (fun i => (p i).slot k)) → g.ok (fun i => (p i).low)

variable {z g} {A B : I → Ty s} {n : Nat}

theorem first (h : Check z g 0 A) : Check z g n A := by
  cases n with
  | zero => exact h
  | succ n => exact fun p a e _ => h p a e

theorem padded {p : I → Path s} (hp : g.moves.mem p) (e : ∀ i, Offers z (A i) (p i))
    (r : ∀ i, rank (A i) ≤ 0) (bad : ¬ g.ok (fun i => (p i).low)) (k : Nat) :
    Check z g 0 (fun i => (p i).slot k) := by
  intro q _ h
  have noLow (i : I) (b : (p i).low) : Offers z z.U (q i) := by
    have u : Offers z ((p i).slot k) (q i) := h i
    rcases zeroSlots (r i) (e i) with v | v
    · rw [v] at u; exact u
    · rw [v] at b; cases b
  rcases z.noLow with t | ⟨_,t⟩
  · apply g.down _ (g.flip t _ (g.moves.map hp Path.low) bad)
    intro i a b
    have u := noLow i b
    rw [t] at u
    rw [show q i = fixed w False from u] at a
    exact a
  · apply False.elim (bad (g.down _ g.empty))
    intro i b
    have u := noLow i b
    rw [t] at u
    cases u

theorem stable (r : ∀ i, rank (A i) ≤ n) : Check z g n A ↔ Check z g (n+1) A := by
  induction n generalizing A with
  | zero =>
    refine ⟨first,?_⟩
    intro f p hp e
    exact Classical.byContradiction (fun b => b (f p hp e (padded hp e r b)))
  | succ n ih =>
    constructor
    · intro f p hp e h
      exact f p hp e (fun k => (ih (fun i => smaller (r i) (e i) k)).mpr (h k))
    · intro f p hp e h
      exact f p hp e (fun k => (ih (fun i => smaller (r i) (e i) k)).mp (h k))

theorem monotone (a : g.moves.mem A) (u : ∀ i, Sub (A i) (B i)) (h : Check z g n A) :
    Check z g n B := by
  induction n generalizing A B
  all_goals
    intro p hp e
    obtain ⟨q,hq,v⟩ := g.moves.select (g.moves.pair a hp) (fixed w False)
      (fun t q => Offers z t.1 q ∧ Below q t.2) (fun i => project (u i) (e i))
  case zero => exact g.down (fun i => (v i).2.1) (h q hq (fun i => (v i).1))
  case succ n ih =>
    intro k
    exact g.down (fun i => (v i).2.1) (h q hq (fun i => (v i).1)
      (fun j => ih (g.moves.map hp (fun t => t.slot j)) (fun i => (v i).2.2 j) (k j)))

theorem arrow (a : g.moves.mem A) :
    Check z g (n+1) (fun i => arr (A i) (B i)) ↔
    (Check z g n A → Check z g (n+1) B) := by
  constructor
  · intro f t p hp e k
    apply f _ (g.moves.map₂ a hp Path.push) (fun i => ⟨p i,e i,rfl⟩)
    intro j
    cases j with
    | zero => exact t
    | succ j => exact k j
  · intro f p hp e k
    let tail := fun t : Path s => Path.mk t.low (fun j => t.slot (j+1))
    have step (i) : (p i).slot 0 = A i ∧ Offers z (B i) (tail (p i)) := by
      obtain ⟨q,h,eq⟩ := e i
      rw [eq]
      exact ⟨rfl,h⟩
    have t := k 0
    rw [funext fun i => (step i).1] at t
    exact f t (fun i => tail (p i)) (g.moves.map hp tail) (fun i => (step i).2) (fun j => k (j+1))

theorem meetTest (a : g.moves.mem A) (b : g.moves.mem B) :
    Check z g n (fun i => meet (A i) (B i)) ↔
    ∀ f : I → Bool, g.moves.mem f → Check z g n (fun i => if f i then A i else B i) := by
  constructor
  · intro h f _
    apply monotone (g.moves.map₂ a b meet) _ h
    intro i
    cases e : f i <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact .right
    · exact .left
  · intro h
    cases n <;>
      intro p hp e
    all_goals
      obtain ⟨f,hf,v⟩ := g.moves.select (g.moves.pair (g.moves.pair a b) hp) false
        (fun t b => Offers z (if b then t.1.1 else t.1.2) t.2) (by
          intro i
          rcases e i with l | r
          · exact ⟨true,l⟩
          · exact ⟨false,r⟩)
      exact h f hf p hp v

theorem atoms (f : I → Bool) (hf : g.moves.mem f) :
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
      · apply h _ (g.moves.map hf (fun x => if x then fixed z.U True else fixed w False))
        intro i; cases e : f i <;> simp [e,Offers]
    · intro h p _ e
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

theorem low_false (z : Kit s) (g : Board z I) (n : Nat) :
    ¬ Check z g n (fun _ => w) :=
  fun h => g.reject ((atoms (z := z) (n := n) (g := g) (fun _ => true) (g.moves.const true)).mp h |>
    g.down (fun _ _ => rfl))

end Board

/- The original self-dual game interface. -/
def Check (z : Kit s) (g : Game I) : Nat → (I → Ty s) → Prop
  | 0, A => ∀ p : I → Path s, (∀ i, Offers z (A i) (p i)) → g.ok (fun i => (p i).low)
  | n+1, A => ∀ p : I → Path s, (∀ i, Offers z (A i) (p i)) →
      (∀ k, Check z g n (fun i => (p i).slot k)) → g.ok (fun i => (p i).low)

variable {z : Kit s} {g : Game I} {A B : I → Ty s} {n : Nat}

theorem board_iff : Board.Check z (g.board z) n A ↔ Check z g n A := by
  induction n generalizing A with
  | zero => simp [Board.Check,Check,Game.board,Choices.free]
  | succ n ih =>
    simp only [Board.Check,Check,ih]
    simp [Game.board,Choices.free]

theorem first (h : Check z g 0 A) : Check z g n A :=
  by
    cases n with
    | zero => exact h
    | succ n => exact fun p e _ => h p e

theorem padded {p : I → Path s} (e : ∀ i, Offers z (A i) (p i))
    (r : ∀ i, rank (A i) ≤ 0) (bad : ¬ g.ok (fun i => (p i).low)) (k : Nat) :
    Check z g 0 (fun i => (p i).slot k) :=
  board_iff.mp (Board.padded (g := g.board z) trivial e r bad k)

theorem stable (r : ∀ i, rank (A i) ≤ n) : Check z g n A ↔ Check z g (n+1) A :=
  board_iff.symm.trans ((Board.stable r).trans board_iff)

theorem monotone (u : ∀ i, Sub (A i) (B i)) (a : Check z g n A) :
    Check z g n B :=
  board_iff.mp (Board.monotone trivial u (board_iff.mpr a))

theorem arrow :
    Check z g (n+1) (fun i => arr (A i) (B i)) ↔
    (Check z g n A → Check z g (n+1) B) :=
  by rw [← board_iff,← board_iff,← board_iff]; exact Board.arrow trivial

theorem meetTest :
    Check z g n (fun i => meet (A i) (B i)) ↔
    ∀ f : I → Bool, Check z g n (fun i => if f i then A i else B i) :=
  by
    simp only [← board_iff,Board.meetTest (g := g.board z) (A := A) (B := B) trivial trivial]
    exact ⟨fun h f => h f trivial,fun h f _ => h f⟩

theorem atoms (f : I → Bool) :
    Check z g n (fun i => if f i then w else phi z.p) ↔ g.ok (fun i => f i = true) :=
  board_iff.symm.trans (Board.atoms f trivial)

theorem low_false (z : Kit s) (g : Game I) (n : Nat) :
    ¬ Check z g n (fun _ => w) :=
  fun h => Board.low_false z (g.board z) n (board_iff.mpr h)

end FrontierResearch.Family
