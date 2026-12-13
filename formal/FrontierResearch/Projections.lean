import FrontierResearch.Control

namespace FrontierResearch.Projections
open Rules Ty Sys
variable {s : Sys} {A B C D : Ty s}

/-- Pass two typings of the same subject through a common test. -/
def R : Ty s → Ty s → Prop
  | meet a b, c => R a c ∧ R b c
  | a, meet b c => R a b ∧ R a c
  | phi _, _ | top _, _ | _, phi _ | _, top _ => True
  | w, w => False
  | w, arr _ b => R w b
  | arr _ b, w => R b w
  | arr a b, arr c d => R a c → R b d
termination_by a b => (sizeOf a, sizeOf b)

theorem left (A B C : Ty s) : R (meet A B) C ↔ R A C ∧ R B C := by
  rw [R]

theorem right (A B C : Ty s) : R A (meet B C) ↔ R A B ∧ R A C := by
  induction A with
  | meet X Y h k =>
    rw [left,h,k,left,left]
    exact ⟨fun a => ⟨⟨a.1.1,a.2.1⟩,⟨a.1.2,a.2.2⟩⟩,
           fun a => ⟨⟨a.1.1,a.2.1⟩,⟨a.1.2,a.2.2⟩⟩⟩
  | _ => simp [R]

theorem phiAll (p : s ≠ Sc) (A : Ty s) : R (phi p) A := by
  induction A with
  | meet _ _ f g => exact (right ..).mpr ⟨f,g⟩
  | _ => simp [R]

theorem topAll (u : Universal s) (A : Ty s) : R (top u) A := by
  induction A with
  | meet _ _ f g => exact (right ..).mpr ⟨f,g⟩
  | _ => simp [R]

theorem swap (A B : Ty s) : R A B ↔ R B A := by
  induction A generalizing B with
  | meet _ _ f g => rw [left,right,f,g]
  | w =>
    induction B with
    | meet _ _ f g => rw [right,left,f,g]
    | arr _ _ _ g => rw [R,R,g]
    | _ => simp [R]
  | phi p =>
    refine iff_of_true (phiAll p B) ?_
    induction B with
    | meet _ _ f g => exact (left ..).mpr ⟨f,g⟩
    | _ => simp [R]
  | top u =>
    refine iff_of_true (topAll u B) ?_
    induction B with
    | meet _ _ f g => exact (left ..).mpr ⟨f,g⟩
    | _ => simp [R]
  | arr a b f g =>
    induction B with
    | meet _ _ h k => rw [right,left,h,k]
    | arr _ _ _ _ => rw [R,R,f,g]
    | w => rw [R,R,g]
    | _ => simp [R]

def Le (A B : Ty s) := ∀ X, R A X → R B X

theorem variance (h : Le C A) (k : Le B D) : Le (arr A B) (arr C D) := by
  intro X
  induction X with
  | meet _ _ f g => rw [right,right]; exact fun v => ⟨f v.1,g v.2⟩
  | w => rw [R,R]; exact k w
  | arr X Y _ _ => rw [R,R]; exact fun v x => k Y (v (h X x))
  | _ => simp [R]

theorem distribute (A B C : Ty s) :
    Le (meet (arr A B) (arr A C)) (arr A (meet B C)) := by
  intro X
  induction X with
  | meet _ _ f g => rw [right,right]; exact fun v => ⟨f v.1,g v.2⟩
  | w => rw [left,R,R,R,left]; exact id
  | arr _ _ _ _ => rw [left,R,R,R,left]; exact fun v x => ⟨v.1 x,v.2 x⟩
  | _ => simp [R]

theorem allOut (h : ∀ X, R B X) : ∀ X, R (arr A B) X := by
  intro X
  induction X with
  | meet _ _ f g => exact (right ..).mpr ⟨f,g⟩
  | arr _ _ _ _ => rw [R]; exact fun _ => h _
  | w => rw [R]; exact h _
  | _ => simp [R]

theorem unfoldW (h : ∀ X, R A X) : ∀ X, R (arr A w) X ↔ R w X := by
  intro X
  induction X with
  | meet _ _ f g => rw [right,right,f,g]
  | arr _ _ _ _ => rw [R,R]; exact ⟨fun v => v (h _),fun v _ => v⟩
  | w => simp [R]
  | _ => simp [R]

theorem mono (other : s ≠ HR) (d : Sub A B) : Le A B := by
  induction d with
  | refl => exact fun _ => id
  | trans _ _ f g => exact fun X h => g X (f X h)
  | left => exact fun _ h => ((left ..).mp h).1
  | right => exact fun _ h => ((left ..).mp h).2
  | pair _ _ f g => exact fun X h => (left ..).mpr ⟨f X h,g X h⟩
  | variance _ _ f g => exact variance f g
  | dist => exact distribute _ _ _
  | greatest u => exact fun X _ => topAll u X
  | etaTop u => exact fun X _ => allOut (topAll u) X
  | wPhi p | phiIn p => exact fun X _ => phiAll p X
  | phiOut p => exact fun X _ => allOut (phiAll p) X
  | hlIn p _ => exact fun X => (unfoldW (phiAll p) X).mp
  | hlOut p _ => exact fun X => (unfoldW (phiAll p) X).mpr
  | scIn u _ => exact fun X => (unfoldW (topAll u) X).mp
  | scOut u _ => exact fun X => (unfoldW (topAll u) X).mpr
  | iIn _ h | iOut _ h => exact False.elim (other h)

/-- A final syntax rule, before any meets or subsumption. -/
private inductive Intro : List (Ty s) → Tm → Ty s → Prop where
  | var : Γ[i]? = some U → Intro Γ (.var i) U
  | lam : Has (U :: Γ) m V → Intro Γ (.lam m) (arr U V)
  | app : Has Γ m (arr U V) → Has Γ n U → Intro Γ (.app m n) V

private theorem second (other : s ≠ HR) {Γ t} (d : Has Γ t B)
    (h : ∀ X, Intro Γ t X → R A X) : R A B := by
  induction d with
  | var e => exact h _ (.var e)
  | lam f _ => exact h _ (.lam f)
  | app f x _ _ => exact h _ (.app f x)
  | both _ _ p q => exact (right ..).mpr ⟨p h,q h⟩
  | sub _ u p => exact (swap ..).mpr (mono other u _ ((swap ..).mp (p h)))
  | any u => exact (swap ..).mpr (topAll u _)

def Related (Γ Δ : List (Ty s)) :=
  ∀ (i : Nat) A B, Γ[i]? = some A → Δ[i]? = some B → R A B

theorem paired (other : s ≠ HR) {Γ Δ m} (d : Has Γ m A) (e : Has Δ m B)
    (h : Related Γ Δ) : R A B := by
  induction d generalizing Δ B with
  | var v =>
    apply second other e
    intro X g
    cases g with
    | var t => exact h _ _ _ v t
  | lam _ ih =>
    apply second other e
    intro X g
    cases g with
    | lam t =>
      rw [R]
      intro a
      apply ih t
      intro i U V u v
      cases i with
      | zero =>
        have x := Option.some.inj u
        have y := Option.some.inj v
        cases x; cases y; exact a
      | succ j => exact h j U V u v
  | app _ _ f x =>
    apply second other e
    intro X g
    cases g with
    | app p q =>
      have k := f p h
      rw [R] at k
      exact k (x q h)
  | both _ _ f g => exact (left ..).mpr ⟨f e h,g e h⟩
  | sub _ u p => exact mono other u _ (p e h)
  | any u => exact topAll u _

def first (T : Ty s) := arr w (arr T w)
def last (T : Ty s) := arr T (arr w w)
def opposite (T : Ty s) := meet (first T) (last T)

theorem separate (T : Ty s) : Inhab (first T) ∧ Inhab (last T) :=
  ⟨⟨.lam (.lam (.var 1)), by simp [Scoped], .lam (.lam (.var rfl))⟩,
   ⟨.lam (.lam (.var 0)), by simp [Scoped], .lam (.lam (.var rfl))⟩⟩

theorem truth (T : Ty s) : Control.Holds (opposite T) :=
  ⟨fun h _ => h,fun _ h => h⟩

theorem incompatible (other : s ≠ HR) (T : Ty s) (free : R T w) :
    ¬ Inhab (opposite T) := by
  rintro ⟨m,_,d⟩
  have k := paired other (Has.sub d .left) (Has.sub d .right)
    (by intro i _ _ h; simp at h)
  change R (first T) (last T) at k
  unfold first last at k
  rw [R] at k
  have v := k ((swap ..).mpr free)
  rw [R] at v
  have bad := v free
  rw [R] at bad
  exact bad

theorem four :
    (¬ Inhab (s := HL) (opposite (phi (by intro h; cases h)))) ∧
    (¬ Inhab (s := Sc) (opposite (top trivial))) ∧
    (¬ Inhab (s := CDZ) (opposite (top trivial))) ∧
    (¬ Inhab (s := DHM) (opposite (top trivial))) := by
  refine ⟨incompatible ?_ _ (phiAll _ _), incompatible ?_ _ (topAll _ _),
          incompatible ?_ _ (topAll _ _), incompatible ?_ _ (topAll _ _)⟩
  all_goals intro e; cases e

end FrontierResearch.Projections

namespace FrontierResearch.Projections
open Rules Ty
variable {s : Sys}

/-- Any preorder using the source idempotence and monotonicity rules admits pairing. -/
theorem pair_from_source (r : Ty s → Ty s → Prop)
    (trans : ∀ {a b c}, r a b → r b c → r a c)
    (idem : ∀ a, r a (meet a a))
    (mon : ∀ {a b c d}, r a c → r b d → r (meet a b) (meet c d))
    {x y z} (f : r x y) (g : r x z) : r x (meet y z) :=
  trans (idem x) (mon f g)

/-- Conversely our meet rules realize both source rules. -/
theorem source_meet :
    (∀ a : Ty s, Sub a (meet a a)) ∧
    (∀ a b c d : Ty s, Sub a c → Sub b d → Sub (meet a b) (meet c d)) :=
  ⟨fun _ => .pair .refl .refl,
   fun _ _ _ _ f g => .pair (.trans .left f) (.trans .right g)⟩

end FrontierResearch.Projections
