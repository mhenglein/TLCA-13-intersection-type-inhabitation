import FrontierResearch.Rules

namespace FrontierResearch.Transfer
open Rules Sys Ty

variable {s t : Sys}

/-- Obligations for an atom substitution, including both halves of each equation. -/
structure Change (s t : Sys) where
  f : Ty s → Ty t
  arrow : ∀ A B, f (arr A B) = arr (f A) (f B)
  inter : ∀ A B, f (meet A B) = meet (f A) (f B)
  universal : ∀ u : Universal s, ∃ v : Universal t, f (top u) = top v
  below : ∀ p : s ≠ Sc, Sub (f w) (f (phi p))
  phiLaw : ∀ p : s ≠ Sc,
    Sub (arr (f w) (f (phi p))) (f (phi p)) ∧ Sub (f (phi p)) (arr (f w) (f (phi p)))
  hlLaw : ∀ p : s ≠ Sc, s = HL ∨ s = CDZ →
    Sub (arr (f (phi p)) (f w)) (f w) ∧ Sub (f w) (arr (f (phi p)) (f w))
  scLaw : ∀ u : Universal s, s = Sc ∨ s = DHM →
    Sub (arr (f (top u)) (f w)) (f w) ∧ Sub (f w) (arr (f (top u)) (f w))
  other : s ≠ HR

namespace Change
variable (c : Change s t) {A B : Ty s}

theorem sub (h : Sub A B) : Sub (c.f A) (c.f B) := by
  induction h with
  | refl => exact .refl
  | trans _ _ i j => exact .trans i j
  | left => rw [c.inter]; exact .left
  | right => rw [c.inter]; exact .right
  | pair _ _ i j => rw [c.inter]; exact .pair i j
  | variance _ _ i j => rw [c.arrow,c.arrow]; exact .variance i j
  | dist => simp only [c.arrow,c.inter]; exact .dist
  | greatest u =>
    obtain ⟨v,e⟩ := c.universal u
    rw [e]; exact .greatest v
  | etaTop u =>
    obtain ⟨v,e⟩ := c.universal u
    rw [c.arrow,e]; exact .etaTop v
  | wPhi p => exact c.below p
  | phiIn p => rw [c.arrow]; exact (c.phiLaw p).1
  | phiOut p => rw [c.arrow]; exact (c.phiLaw p).2
  | hlIn p h => rw [c.arrow]; exact (c.hlLaw p h).1
  | hlOut p h => rw [c.arrow]; exact (c.hlLaw p h).2
  | scIn u h => rw [c.arrow]; exact (c.scLaw u h).1
  | scOut u h => rw [c.arrow]; exact (c.scLaw u h).2
  | iIn _ e | iOut _ e => exact False.elim (c.other e)

theorem typed {Γ m} (h : Has Γ m A) : Has (Γ.map c.f) m (c.f A) := by
  induction h with
  | var e => exact .var (by rw [List.getElem?_map,e]; rfl)
  | lam _ i => rw [c.arrow]; exact .lam i
  | app _ _ i j => rw [c.arrow] at i; exact .app i j
  | both _ _ i j => rw [c.inter]; exact .both i j
  | sub _ h i => exact .sub i (c.sub h)
  | any u =>
    obtain ⟨v,e⟩ := c.universal u
    rw [e]; exact .any v

theorem closed (h : Inhab A) : Inhab (c.f A) := by
  obtain ⟨m,k,d⟩ := h
  exact ⟨m,k,c.typed d⟩
end Change

def erase : Ty s → Ty Sc
  | w => w
  | phi _ | top _ => top trivial
  | arr a b => arr (erase a) (erase b)
  | meet a b => meet (erase a) (erase b)

def toScott (h : s ≠ HR) : Change s Sc where
  f := erase
  arrow _ _ := rfl
  inter _ _ := rfl
  universal _ := ⟨trivial,rfl⟩
  below _ := .greatest (show Universal Sc from trivial)
  phiLaw _ := ⟨.greatest (show Universal Sc from trivial), .trans (.etaTop (show Universal Sc from trivial)) (.variance (.greatest (show Universal Sc from trivial)) .refl)⟩
  hlLaw _ _ := ⟨.scIn (show Universal Sc from trivial) (.inl rfl), .scOut (show Universal Sc from trivial) (.inl rfl)⟩
  scLaw _ _ := ⟨.scIn (show Universal Sc from trivial) (.inl rfl), .scOut (show Universal Sc from trivial) (.inl rfl)⟩
  other := h

def incl : Ty Sc → Ty DHM
  | w => w
  | top _ => top trivial
  | phi p => False.elim (p rfl)
  | arr a b => arr (incl a) (incl b)
  | meet a b => meet (incl a) (incl b)

def toDHM : Change Sc DHM where
  f := incl
  arrow _ _ := rfl
  inter _ _ := rfl
  universal _ := ⟨trivial,rfl⟩
  below p := False.elim (p rfl)
  phiLaw p := False.elim (p rfl)
  hlLaw p := False.elim (p rfl)
  scLaw _ _ := ⟨.scIn (show Universal DHM from trivial) (.inr rfl),.scOut (show Universal DHM from trivial) (.inr rfl)⟩
  other := by intro e; cases e

def keep : Ty HL → Ty CDZ
  | w => w
  | phi _ => phi (by intro h; cases h)
  | top u => False.elim u
  | arr a b => arr (keep a) (keep b)
  | meet a b => meet (keep a) (keep b)

def toCDZ : Change HL CDZ where
  f := keep
  arrow _ _ := rfl
  inter _ _ := rfl
  universal u := False.elim u
  below _ := .wPhi (by intro h; cases h)
  phiLaw _ := ⟨.phiIn (by intro h; cases h),.phiOut (by intro h; cases h)⟩
  hlLaw _ _ := ⟨.hlIn (by intro h; cases h) (.inr rfl),.hlOut (by intro h; cases h) (.inr rfl)⟩
  scLaw u := False.elim u
  other := by intro e; cases e

theorem retract (A : Ty Sc) : erase (incl A) = A := by
  induction A with
  | phi p => exact False.elim (p rfl)
  | w | top _ => rfl
  | arr _ _ i j | meet _ _ i j => simp only [incl,erase,i,j]

theorem order_iff (A B : Ty Sc) : Sub (incl A) (incl B) ↔ Sub A B := by
  refine ⟨fun h => ?_,toDHM.sub⟩
  have k : Sub (erase (incl A)) (erase (incl B)) := (toScott (by intro h; cases h)).sub h
  rwa [retract,retract] at k

theorem typing_iff (Γ : List (Ty Sc)) (m : Tm) (A : Ty Sc) :
    Has (Γ.map incl) m (incl A) ↔ Has Γ m A := by
  refine ⟨fun h => ?_,toDHM.typed⟩
  have k : Has ((Γ.map incl).map erase) m (erase (incl A)) := (toScott (by intro h; cases h)).typed h
  have e : (erase ∘ incl) = id := funext retract
  rwa [List.map_map,e,List.map_id,retract] at k

theorem inhab_iff (A : Ty Sc) : Inhab (incl A) ↔ Inhab A := by
  refine ⟨?_,toDHM.closed⟩
  rintro ⟨m,k,d⟩
  exact ⟨m,k,(typing_iff [] m A).mp d⟩

/-- A test that recognizes types ending only in Ω. -/
def Full : Ty s → Prop
  | top _ => True
  | w | phi _ => False
  | meet a b => Full a ∧ Full b
  | arr _ b => Full b

theorem full_sub {A B : Ty s} (d : Sub A B) : Full A → Full B := by
  induction d with
  | trans _ _ i j => exact fun h => j (i h)
  | left => exact fun h => h.1
  | right => exact fun h => h.2
  | pair _ _ i j => exact fun h => ⟨i h,j h⟩
  | iIn _ _ => exact fun h => h.1
  | iOut _ _ => exact fun h => False.elim h
  | variance _ _ _ j => exact j
  | greatest _ => exact fun _ => True.intro
  | _ => exact id

theorem full_var {A B : Ty s} (d : Has [A] (.var 0) B) : Full A → Full B := by
  generalize e : Tm.var 0 = m at d
  generalize g : [A] = Γ at d
  induction d with
  | var h =>
    cases e; cases g
    have k := Option.some.inj h
    cases k
    exact id
  | both _ _ i j => exact fun h => ⟨i e g h,j e g h⟩
  | sub _ u i => exact fun h => full_sub u (i e g h)
  | any _ => exact fun _ => True.intro
  | lam | app => cases e

/-- At an arrow, identity must return an unrestricted result on unrestricted input. -/
def AllowsId : Ty s → Prop
  | w => s = HL ∨ s = CDZ
  | top _ | phi _ => True
  | meet a b => AllowsId a ∧ AllowsId b
  | arr a b => Full a → Full b

theorem allows_sub (o : s ≠ HR) {A B : Ty s} (d : Sub A B) :
    AllowsId A → AllowsId B := by
  induction d with
  | refl => exact id
  | trans _ _ i j => exact fun h => j (i h)
  | left => exact fun h => h.1
  | right => exact fun h => h.2
  | pair _ _ i j => exact fun h => ⟨i h,j h⟩
  | variance a b _ _ => exact fun h x => full_sub b (h (full_sub a x))
  | dist => exact fun h x => ⟨h.1 x,h.2 x⟩
  | hlIn _ e => exact fun _ => e
  | scIn _ _ => exact fun h => False.elim (h True.intro)
  | scOut _ e =>
    intro h
    change s = HL ∨ s = CDZ at h
    rcases h with rfl | rfl <;> rcases e with e | e <;> cases e
  | phiOut _ | hlOut _ _ => exact fun _ => id
  | etaTop _ => exact fun _ _ => True.intro
  | wPhi _ | greatest _ | phiIn _ => exact fun _ => True.intro
  | iIn _ e | iOut _ e => exact False.elim (o e)

theorem allows_id (o : s ≠ HR) {A : Ty s} (d : Has [] ident A) : AllowsId A := by
  generalize e : ident = m at d
  generalize g : ([] : List (Ty s)) = Γ at d
  induction d with
  | lam h _ => cases e; cases g; exact full_var h
  | both _ _ i j => exact ⟨i e g,j e g⟩
  | sub _ u i => exact allows_sub o u (i e g)
  | any _ => exact True.intro
  | var | app => cases e

theorem identity_loss (u : Universal s) (p : s ≠ Sc) (o : s ≠ HR) :
    Has [] ident (erase (arr (top u) (phi p))) ∧
    ¬ Has [] ident (arr (top u) (phi p)) ∧ Inhab (arr (top u) (phi p)) := by
  refine ⟨identity [] (top (s := Sc) trivial),fun h => allows_id o h True.intro,?_⟩
  exact ⟨.lam ident, Nat.zero_lt_succ 1,
    .lam (.sub (.lam (.sub (.var rfl) (.wPhi p))) (.phiIn p))⟩

end FrontierResearch.Transfer
