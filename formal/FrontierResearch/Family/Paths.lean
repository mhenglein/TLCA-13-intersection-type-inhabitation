import FrontierResearch.Rules

namespace FrontierResearch.Family
open Rules Sys Ty

variable {s : Sys}

/-- U is the domain in U → ω ≃ ω. -/
structure Kit (s : Sys) where
  p : s ≠ Sc
  h : s ≠ HR
  U : Ty s
  ordinary : s = HL ∨ s = CDZ → U = phi p
  universal : ∀ u : Universal s, s = Sc ∨ s = DHM → U = top u
  above : Sub w U
  noLow : U = phi p ∨ ∃ u, U = top u

def hl : Kit HL :=
  ⟨(by intro e; cases e), (by intro e; cases e), phi (by intro e; cases e), fun _ => rfl,
    (by intro _ e; rcases e with e | e <;> cases e), .wPhi (by intro e; cases e), .inl rfl⟩
def cdz : Kit CDZ :=
  ⟨(by intro e; cases e), (by intro e; cases e), phi (by intro e; cases e), fun _ => rfl,
    (by intro _ e; rcases e with e | e <;> cases e), .wPhi (by intro e; cases e), .inl rfl⟩
def dhm : Kit DHM :=
  ⟨(by intro e; cases e), (by intro e; cases e), top trivial, (by rintro (e|e) <;> cases e),
    fun _ _ => rfl, .greatest (show Universal DHM from trivial), .inr ⟨trivial,rfl⟩⟩

structure Path (s : Sys) where
  low : Prop
  slot : Nat → Ty s

def Path.push (A : Ty s) (q : Path s) : Path s :=
  ⟨q.low, fun | 0 => A | i+1 => q.slot i⟩

def fixed (A : Ty s) (low : Prop) : Path s := ⟨low, fun _ => A⟩

theorem repeat_push (A : Ty s) (b : Prop) :
    Path.push A (fixed A b) = fixed A b := by
  unfold Path.push fixed
  congr 1
  funext i; cases i <;> rfl

variable (z : Kit s)

/-- The two atomic inequalities for the duplicate gate in Form.neg. -/
theorem fold_low (e : s = HL ∨ s = CDZ) :
    Sub (s := s) (arr (phi z.p) (arr (phi z.p) w)) w :=
  .trans (.variance .refl (.hlIn z.p e)) (.hlIn z.p e)

theorem fold_high : Sub (s := s) (arr w (arr w w)) (phi z.p) :=
  .trans (.variance .refl (.trans (.variance .refl (.wPhi z.p)) (.phiIn z.p))) (.phiIn z.p)

def Offers : Ty s → Path s → Prop
  | w, p => p = fixed z.U True
  | phi _, p => p = fixed w False
  | top _, _ => False
  | meet A B, p => Offers A p ∨ Offers B p
  | arr A B, p => ∃ q, Offers B q ∧ p = q.push A

def rank : Ty s → Nat
  | w | phi _ | top _ => 0
  | meet A B => max (rank A) (rank B)
  | arr A B => max (rank A + 1) (rank B)

variable {z} {A B : Ty s} {p q : Path s}

theorem zeroSlots (r : rank A ≤ 0) (e : Offers z A p) :
    p = fixed z.U True ∨ p = fixed w False := by
  induction A with
  | w => exact .inl e
  | phi _ => exact .inr e
  | top _ => cases e
  | arr _ _ => simp [rank] at r
  | meet _ _ a b =>
    rw [rank,Nat.max_le] at r
    exact Or.elim e (a r.1) (b r.2)

theorem smaller {n} (r : rank A ≤ n+1) (e : Offers z A p) (k : Nat) :
    rank (p.slot k) ≤ n := by
  induction A generalizing p k with
  | w =>
    obtain rfl : p = fixed z.U True := e
    change rank z.U ≤ n
    rcases z.noLow with t | ⟨_,t⟩ <;> rw [t,rank] <;> exact Nat.zero_le _
  | phi _ =>
    obtain rfl : p = fixed w False := e
    exact Nat.zero_le _
  | top _ => cases e
  | meet _ _ a b =>
    rw [rank,Nat.max_le] at r
    exact Or.elim e (fun f => a r.1 f k) (fun f => b r.2 f k)
  | arr _ _ _ b =>
    rw [rank,Nat.max_le] at r
    obtain ⟨q,h,rfl⟩ := e
    cases k with
    | zero => exact Nat.le_of_succ_le_succ r.1
    | succ k => exact b r.2 h k

/-- A lower path can require ω on more rows and accepts larger inputs. -/
def Below (q p : Path s) := (p.low → q.low) ∧ ∀ k, Sub (p.slot k) (q.slot k)

theorem Below.same (p : Path s) : Below p p := ⟨id,fun _ => .refl⟩

theorem Below.comp {t : Path s} (a : Below q p) (b : Below t q) : Below t p :=
  ⟨fun v => b.1 (a.1 v),fun k => .trans (a.2 k) (b.2 k)⟩

theorem project (d : Sub A B) (e : Offers z B p) :
    ∃ q, Offers z A q ∧ Below q p := by
  induction d generalizing p with
  | refl => exact ⟨_,e,.same _⟩
  | trans _ _ a b =>
    obtain ⟨q,g,i⟩ := b e
    obtain ⟨t,h,j⟩ := a g
    exact ⟨_,h,i.comp j⟩
  | left => exact ⟨_,Or.inl e,.same _⟩
  | right => exact ⟨_,Or.inr e,.same _⟩
  | pair _ _ a b => exact Or.elim e a b
  | @variance a b c _ v _ _ j =>
    obtain ⟨q,f,rfl⟩ := e
    obtain ⟨t,h,i⟩ := j f
    refine ⟨_,⟨_,h,rfl⟩,i.1,?_⟩
    intro k; cases k with
    | zero => exact v
    | succ k => exact i.2 k
  | dist =>
    obtain ⟨q,h,rfl⟩ := e
    rcases h with m | m
    · exact ⟨_,Or.inl ⟨_,m,rfl⟩,.same _⟩
    · exact ⟨_,Or.inr ⟨_,m,rfl⟩,.same _⟩
  | greatest _ => cases e
  | etaTop _ => obtain ⟨_,h,_⟩ := e; cases h
  | wPhi _ =>
    obtain rfl : p = fixed w False := e
    exact ⟨_,rfl,fun _ => True.intro,fun _ => z.above⟩
  | phiIn _ | phiOut _ => simp only [Offers,exists_eq_left,repeat_push] at *; subst p; exact .same _
  | hlIn _ h | hlOut _ h =>
    simp only [Offers,exists_eq_left,← z.ordinary h,repeat_push] at *
    subst p; exact .same _
  | scIn u h | scOut u h =>
    simp only [Offers,exists_eq_left,← z.universal u h,repeat_push] at *
    subst p; exact .same _
  | iIn _ h | iOut _ h => exact False.elim (z.h h)

end FrontierResearch.Family
