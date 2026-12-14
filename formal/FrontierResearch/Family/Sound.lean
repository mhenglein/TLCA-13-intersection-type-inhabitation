import FrontierResearch.Family.Test
import FrontierResearch.Projections

namespace FrontierResearch.Family
open Rules Sys Ty
variable {s : Sys}

/-- Only abstraction and application need a common bound on their input ranks. -/
inductive Cap (n : Nat) : List (Ty s) → Tm → Ty s → Prop where
  | var : Γ[i]? = some A → Cap n Γ (.var i) A
  | lam : rank A ≤ n → Cap n (A :: Γ) m B → Cap n Γ (.lam m) (arr A B)
  | app : rank A ≤ n → Cap n Γ m (arr A B) → Cap n Γ t A → Cap n Γ (.app m t) B
  | both : Cap n Γ m A → Cap n Γ m B → Cap n Γ m (meet A B)
  | sub : Cap n Γ m A → Sub A B → Cap n Γ m B
  | any (u : Universal s) : Cap n Γ m (top u)

variable {Γ : List (Ty s)} {m : Tm} {X : Ty s} {n k : Nat}

theorem Cap.raise (h : n ≤ k) (d : Cap n Γ m X) : Cap k Γ m X := by
  induction d with
  | var i => exact .var i
  | app r _ _ a b => exact .app (Nat.le_trans r h) a b
  | lam r _ a => exact .lam (Nat.le_trans r h) a
  | both _ _ a b => exact .both a b
  | sub _ v a => exact .sub a v
  | any u => exact .any u

theorem bound (d : Has Γ m X) : ∃ n, Cap n Γ m X := by
  induction d with
  | var i => exact ⟨0,.var i⟩
  | @lam A _ _ _ _ a =>
    obtain ⟨i,f⟩ := a
    exact ⟨_,.lam (Nat.le_max_left (rank A) i) (f.raise (Nat.le_max_right ..))⟩
  | @app _ _ A _ _ _ _ a b =>
    obtain ⟨i,f⟩ := a
    obtain ⟨j,t⟩ := b
    exact ⟨_,.app (Nat.le_max_left (rank A) (max i j))
      (f.raise (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)))
      (t.raise (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)))⟩
  | both _ _ a b =>
    obtain ⟨i,f⟩ := a
    obtain ⟨j,t⟩ := b
    exact ⟨_,.both (f.raise (Nat.le_max_left i j)) (t.raise (Nat.le_max_right ..))⟩
  | sub _ v a =>
    obtain ⟨i,f⟩ := a
    exact ⟨i,.sub f v⟩
  | any u => exact ⟨0,.any u⟩

def Core (n : Nat) (Γ : List (Ty s)) : Tm → Ty s → Prop
  | .var i, A => Γ[i]? = some A
  | .app f t, A => ∃ B, rank B ≤ n ∧ Cap n Γ f (arr B A) ∧ Cap n Γ t B
  | .lam m, A => ∃ B C, A = arr B C ∧ rank B ≤ n ∧ Cap n (B :: Γ) m C

variable {z : Kit s}

theorem expose (d : Cap n Γ m X) {p} (h : Offers z X p) :
    ∃ Y, Core n Γ m Y ∧ ∃ q, Offers z Y q ∧ Below q p := by
  induction d generalizing p with
  | var i => exact ⟨_,i,_,h,.same _⟩
  | app r f x _ _ => exact ⟨_,⟨_,r,f,x⟩,_,h,.same _⟩
  | lam r d _ => exact ⟨_,⟨_,_,rfl,r,d⟩,_,h,.same _⟩
  | both _ _ a b => exact Or.elim h a b
  | any _ => cases h
  | sub _ v a =>
    obtain ⟨q,e,i⟩ := project v h
    obtain ⟨Y,c,t,f,j⟩ := a e
    exact ⟨_,c,_,f,i.comp j⟩

variable {I : Type}

namespace Board
variable {g : Board z I}

def Fits (z : Kit s) (g : Board z I) (n : Nat) (G : I → List (Ty s)) :=
  ∀ (k : Nat) (C : I → Ty s), (∀ i, (G i)[k]? = some (C i)) → Check z g n C

/-- Derivations may differ in the rows. Select their last core rule once
    per context and offered path, retaining a common subject. -/
theorem sound {G : I → List (Ty s)} {A : I → Ty s} (d : ∀ i, Cap n (G i) m (A i))
    (aG : g.moves.mem G) (f : Fits z g (n+1) G) : Check z g (n+1) A := by
  induction m generalizing A G
  all_goals
    intro p hp h k
    obtain ⟨C,hC,e⟩ := g.moves.select (g.moves.pair aG hp) w
      (fun x Y => Core n x.1 _ Y ∧ ∃ q, Offers z Y q ∧ Below q x.2)
      (fun i => expose (d i) (h i))
    suffices t : Check z g (n+1) C by
      obtain ⟨q,hq,v⟩ := g.moves.select (g.moves.pair hC hp) (fixed w False)
        (fun x q => Offers z x.1 q ∧ Below q x.2) (fun i => (e i).2)
      exact g.down (fun i => (v i).2.1)
        (t q hq (fun i => (v i).1) (fun j => monotone (g.moves.map hp (fun b => b.slot j))
          (fun i => (v i).2.2 j) (k j)))
  case var a => exact f a C (fun i => (e i).1)
  case app u v a b =>
    obtain ⟨B,hB,mv⟩ := g.moves.select (g.moves.pair aG hC) w
      (fun x Y => rank Y ≤ n ∧ Cap n x.1 u (arr Y x.2) ∧ Cap n x.1 v Y)
      (fun i => (e i).1)
    have arg : Check z g n B :=
      (stable (fun i => (mv i).1)).mpr (b (fun i => (mv i).2.2) aG f)
    exact (arrow hB).mp (a (fun i => (mv i).2.1) aG f) arg
  case lam u a =>
    obtain ⟨B,hB,hb⟩ := g.moves.select (g.moves.pair aG hC) w
      (fun x Y => ∃ Z, x.2 = arr Y Z ∧ rank Y ≤ n ∧ Cap n (Y :: x.1) u Z)
      (fun i => (e i).1)
    obtain ⟨D,v⟩ := Classical.axiomOfChoice hb
    rw [show C = fun i => arr (B i) (D i) from funext (fun i => (v i).1)]
    apply (arrow hB).mpr
    intro b
    apply a (G := fun i => B i :: G i) (fun i => (v i).2.2)
      (g.moves.map₂ hB aG List.cons)
    intro j Y y
    cases j with
    | zero =>
      have eq : B = Y := funext fun i => Option.some.inj (y i)
      rw [← eq]
      exact (stable (fun i => (v i).2.1)).mp b
    | succ j => exact f j Y y

theorem necessary (z : Kit s) (g : Board z I) (d : Inhab X) :
    ∃ k, ∀ n ≥ k, Check z g (n+1) (fun _ => X) := by
  obtain ⟨t,_,a⟩ := d
  obtain ⟨k,c⟩ := bound a
  refine ⟨k,?_⟩
  intro n h
  apply sound (G := fun _ => []) (m := t) (fun _ => c.raise h) (g.moves.const [])
  intro j C e
  apply False.elim (g.reject (g.down _ g.empty))
  intro i _
  have u := e i
  simp at u

/-- The cutoff in a particular derivation can be eliminated once the
    input rank is reached. This bound depends on the input alone. -/
theorem at_rank (z : Kit s) (g : Board z I) (d : Inhab X) (r : rank X ≤ n) :
    Check z g n (fun _ => X) := by
  obtain ⟨k,h⟩ := necessary z g d
  have step (j : Nat) (e : n ≤ j) :
      Check z g n (fun _ => X) ↔ Check z g j (fun _ => X) := by
    induction e with
    | refl => exact Iff.rfl
    | step u ih => exact ih.trans (stable (fun _ => Nat.le_trans r u))
  exact (step (max k n + 1) (Nat.le_succ_of_le (Nat.le_max_right ..))).mpr (h _ (Nat.le_max_left ..))

end Board

variable {g : Game I}

def Fits (z : Kit s) (g : Game I) (n : Nat) (G : I → List (Ty s)) :=
  ∀ (k : Nat) (C : I → Ty s), (∀ i, (G i)[k]? = some (C i)) → Check z g n C

theorem sound {G : I → List (Ty s)} {A : I → Ty s} (d : ∀ i, Cap n (G i) m (A i))
    (f : Fits z g (n+1) G) : Check z g (n+1) A :=
  board_iff.mp (Board.sound d trivial (fun j C h => board_iff.mpr (f j C h)))

theorem necessary (z : Kit s) (g : Game I) (d : Inhab X) :
    ∃ k, ∀ n ≥ k, Check z g (n+1) (fun _ => X) := by
  obtain ⟨k,h⟩ := Board.necessary z (g.board z) d
  exact ⟨k, fun n e => board_iff.mp (h n e)⟩

theorem impossible (z : Kit s) (g : Game I) : ¬ Inhab (s := s) w := by
  intro h
  obtain ⟨n,d⟩ := necessary z g h
  exact low_false z g _ (d n (Nat.le_refl n))

theorem identity_check (z : Kit s) (g : Game I) (n : Nat) :
    Check z g (n+1) (fun _ => arr w w) :=
  arrow.mpr (fun a => False.elim (low_false z g n a))

/-- The restricted converse really is needed. The two projections pass in all
    these models, even though the HL intersection has no common witness. -/
theorem projection_check (z : Kit s) (g : Game I) (n : Nat) :
    Check z g (n+1) (fun _ => Projections.opposite (phi z.p)) := by
  apply meetTest.mpr
  intro f
  let A := fun i => if f i then w else phi z.p
  let B := fun i => if !f i then w else phi z.p
  have eq : (fun i => if f i then Projections.first (phi z.p) else Projections.last (phi z.p)) =
      (fun i => arr (A i) (arr (B i) w)) := by
    funext i
    cases b : f i <;> simp [A,B,b,Projections.first,Projections.last]
  rw [eq]
  apply arrow.mpr
  intro a
  apply arrow.mpr
  intro b
  have ok := (atoms f).mp a
  have opp := (atoms (fun i => !(f i))).mp b
  apply False.elim
  apply (g.dual _).mp _ ok
  apply g.down _ opp
  intro i v
  simp [v]

theorem gap :
    ¬ Inhab (Projections.opposite (phi hl.p)) ∧
    ∀ (J : Type) (d : Game J) (k : Nat),
      Check hl d (k+1) (fun _ => Projections.opposite (phi hl.p)) :=
  ⟨Projections.four.1,fun _ d k => projection_check hl d k⟩

end FrontierResearch.Family
