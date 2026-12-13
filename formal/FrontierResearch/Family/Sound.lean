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

variable {I : Type} {g : Game I}

def Fits (z : Kit s) (g : Game I) (n : Nat) (G : I → List (Ty s)) :=
  ∀ (k : Nat) (C : I → Ty s), (∀ i, (G i)[k]? = some (C i)) → Check z g n C

/-- The derivations in the rows may differ. Their subject is common. -/
theorem sound {G : I → List (Ty s)} {A : I → Ty s} (d : ∀ i, Cap n (G i) m (A i))
    (f : Fits z g (n+1) G) : Check z g (n+1) A := by
  induction m generalizing A G
  all_goals
    intro p h k
    obtain ⟨C,e⟩ := Classical.axiomOfChoice fun i => expose (d i) (h i)
    suffices t : Check z g (n+1) C by
      obtain ⟨q,v⟩ := Classical.axiomOfChoice fun i => (e i).2
      exact g.down (fun i => (v i).2.1)
        (t q (fun i => (v i).1) (fun j => monotone (fun i => (v i).2.2 j) (k j)))
  case var a => exact f a C (fun i => (e i).1)
  case app u v a b =>
    obtain ⟨B,mv⟩ := Classical.axiomOfChoice fun i =>
      show ∃ Y, rank Y ≤ n ∧ Cap n (G i) u (arr Y (C i)) ∧ Cap n (G i) v Y from (e i).1
    have arg : Check z g n B :=
      (stable (fun i => (mv i).1)).mpr (b (fun i => (mv i).2.2) f)
    exact arrow.mp (a (fun i => (mv i).2.1) f) arg
  case lam u a =>
    obtain ⟨B,hb⟩ := Classical.axiomOfChoice fun i =>
      show ∃ Y Z, C i = arr Y Z ∧ rank Y ≤ n ∧ Cap n (Y :: G i) u Z from (e i).1
    obtain ⟨D,v⟩ := Classical.axiomOfChoice hb
    rw [show C = fun i => arr (B i) (D i) from funext (fun i => (v i).1)]
    apply arrow.mpr
    intro b
    apply a (G := fun i => B i :: G i) (fun i => (v i).2.2)
    intro j Y y
    cases j with
    | zero =>
      have eq : B = Y := funext fun i => Option.some.inj (y i)
      rw [← eq]
      exact (stable (fun i => (v i).2.1)).mp b
    | succ j => exact f j Y y

theorem necessary (z : Kit s) (g : Game I) (d : Inhab X) :
    ∃ k, ∀ n ≥ k, Check z g (n+1) (fun _ => X) := by
  obtain ⟨t,_,a⟩ := d
  obtain ⟨k,c⟩ := bound a
  refine ⟨k,?_⟩
  intro n h
  apply sound (G := fun _ => []) (m := t) (fun _ => c.raise h)
  intro j C e
  have none : ¬ Nonempty I := by
    rintro ⟨i⟩
    have u := e i
    simp at u
  exact False.elim (g.reject ((g.dual _).mpr g.reject |> g.down (fun i _ => False.elim (none ⟨i⟩))))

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
