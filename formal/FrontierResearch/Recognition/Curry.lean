import FrontierResearch.Recognition.Ground
import FrontierResearch.Recognition.Search
import FrontierResearch.OneAtom.Alphabet

namespace FrontierResearch.Recognition.Curry
open Computability Tree Recursive.Syntax OneAtom
open Rules (Tm)

variable {p : Nat → Prop} {R : Relation} {Γ : Ctx}

def allowed (p : Nat → Prop) [DecidablePred p] : Ty → Bool
  | .atom i => decide (p i)
  | .arr a b | .meet a b => allowed p a && allowed p b

@[simp] theorem allowed_iff [DecidablePred p] (a : Ty) :
    allowed p a = true ↔ All p a := by
  induction a <;> simp [allowed, All, *]

/-- Track the alphabet of intermediate judgments, including conversion targets. -/
structure Line (p : Nat → Prop) (R : Relation) (Γ : Ctx) where
  term : Tm
  type : Ty
  why : Local p R Γ term type

def application (f x : Line p R Γ) : Option (Line p R Γ) :=
  match f with
  | ⟨m,.arr a b,d⟩ =>
    if h : x.type = a then some ⟨.app m x.term,b,.app d (h ▸ x.why)⟩ else none
  | _ => none

def both (x y : Line p R Γ) : Option (Line p R Γ) :=
  if h : y.term = x.term then some ⟨x.term,.meet x.type y.type,.both x.why (h ▸ y.why)⟩
  else none

def side (right : Bool) (x : Line p R Γ) : Option (Line p R Γ) :=
  match x with
  | ⟨m,.meet a b,d⟩ =>
    if right then some ⟨m,b,.right d⟩ else some ⟨m,a,.left d⟩
  | _ => none

variable [DecidablePred p]

def lookup (p : Nat → Prop) [DecidablePred p] (R : Relation) (Γ : Ctx) (i : Nat) :
    Option (Line p R Γ) :=
  match h : Γ[i]? with
  | some A => if a : allowed p A then some ⟨.var i,A,.var h (allowed_iff A |>.mp a)⟩ else none
  | none => none

theorem lookup_ok {i A} (h : Γ[i]? = some A) (a : All p A) :
    lookup p R Γ i = some ⟨.var i,A,.var h a⟩ := by
  unfold lookup
  split <;> rename_i e <;> rw [h] at e <;> cases e
  simp [a]

def abstractLine (a : Ty) (x : Line p R (a :: Γ)) : Option (Line p R Γ) :=
  if h : allowed p a then some ⟨.lam x.term,.arr a x.type,.lam ((allowed_iff a).mp h) x.why⟩
  else none

def convert (c : Conversion R) (x : Line p R Γ) (b : Ty) (t : Tree) : Option (Line p R Γ) :=
  if h : allowed p b ∧ c.test x.type b t then
    some ⟨x.term,b,.conv x.why ((c.correct _ _).mp ⟨t,h.2⟩) ((allowed_iff _).mp h.1)⟩
  else none

def verify (p : Nat → Prop) [DecidablePred p] (c : Conversion R) (Γ : Ctx) :
    Tree → Option (Line p R Γ)
  | node (node i a) b =>
    match index i with
    | 0 => lookup p R Γ (index a)
    | 1 => (verify p c (read a :: Γ) b).bind (abstractLine (read a))
    | 2 => do application (← verify p c Γ a) (← verify p c Γ b)
    | 3 => do both (← verify p c Γ a) (← verify p c Γ b)
    | 4 => do side false (← verify p c Γ a)
    | 5 => do side true (← verify p c Γ a)
    | _ => match b with
      | node ty cert => do convert c (← verify p c Γ a) (read ty) cert
      | _ => none
  | _ => none

theorem verify_complete (c : Conversion R) {m A} (d : Local p R Γ m A) :
    ∃ t, verify p c Γ t = some ⟨m,A,d⟩ := by
  induction d with
  | @var _ i _ h a => exact ⟨fork 0 (numeral i) leaf, by
      simp only [fork,verify,index_numeral]; exact lookup_ok h a⟩
  | @lam a _ _ _ good _ f =>
    obtain ⟨t,h⟩ := f
    exact ⟨fork 1 (rawCode a) t, by
      simp only [fork, verify, index_numeral]
      rw [read_raw, h]
      simp [abstractLine,good]⟩
  | app _ _ f g =>
    obtain ⟨x,h⟩ := f
    obtain ⟨y,e⟩ := g
    exact ⟨fork 2 x y, by simp [fork,verify,h,e,application]⟩
  | both _ _ f g =>
    obtain ⟨x,h⟩ := f
    obtain ⟨y,e⟩ := g
    exact ⟨fork 3 x y, by simp [fork,verify,h,e,both]⟩
  | left _ f =>
    obtain ⟨t,h⟩ := f
    exact ⟨fork 4 t leaf, by simp [fork,verify,h,side]⟩
  | right _ f =>
    obtain ⟨t,h⟩ := f
    exact ⟨fork 5 t leaf, by simp [fork,verify,h,side]⟩
  | @conv _ _ _ b _ r good f =>
    obtain ⟨x,h⟩ := f
    obtain ⟨y,e⟩ := (c.correct _ _).mpr r
    exact ⟨fork 6 x (node (rawCode b) y), by simp [fork,verify,h,e,convert,good]⟩

def candidate (p : Nat → Prop) [DecidablePred p] (c : Conversion R) (A : Ty) (n : Nat) :
    Option Tm := do
  let x ← verify p c [] (sample n)
  if x.type = A then some x.term else none

theorem candidate_iff (c : Conversion R) (m : Tm) (A : Ty) :
    (∃ n, candidate p c A n = some m) ↔ Local p R [] m A := by
  constructor
  · rintro ⟨n,e⟩
    cases h : verify p c [] (sample n) with
    | none => simp [candidate,h] at e
    | some x =>
      simp [candidate,h] at e
      obtain ⟨rfl,rfl⟩ := e
      exact x.why
  · intro d
    obtain ⟨t,h⟩ := verify_complete c d
    obtain ⟨n,rfl⟩ := sample_surj t
    exact ⟨n, by simp [candidate,h]⟩

def run (p : Nat → Prop) [DecidablePred p] (c : Conversion R) (A : Ty) :=
  firstHit (candidate p c A) 0

theorem run_sound (c : Conversion R) {m A} (h : run p c A = some m) :
    Rules.Scoped 0 m ∧ Local p R [] m A := by
  have d : Local p R [] m A := (candidate_iff c m A).mp (firstHit_sound _ _ _ h)
  exact ⟨wellScoped (forget (fun _ _ r => r) d),d⟩

theorem run_iff (c : Conversion R) (A : Ty) :
    (∃ m, run p c A = some m) ↔ InAlphabet p R A := by
  constructor
  · rintro ⟨m,h⟩
    exact ⟨m,run_sound c h⟩
  · rintro ⟨m,_,d⟩
    obtain ⟨n,h⟩ := (candidate_iff c m A).mpr d
    exact (firstHit_iff _).mpr ⟨n,m,h⟩

private theorem unrestricted (A : Ty) : All (fun _ => True) A := by
  induction A <;> simp [All, *]

theorem run_all (c : Conversion R) (A : Ty) :
    (∃ m, run (fun _ => True) c A = some m) ↔ Closed R A := by
  rw [run_iff]
  constructor
  · rintro ⟨m,h,d⟩
    exact ⟨m,h,forget (fun _ _ r => r) d⟩
  · rintro ⟨m,h,d⟩
    refine ⟨m,h,?_⟩
    suffices ∀ {Γ n B}, Der R Γ n B → Local (fun _ => True) R Γ n B from this d
    intro Γ n B e
    induction e with
    | var v => exact .var v (unrestricted _)
    | lam _ f => exact .lam (unrestricted _) f
    | app _ _ f g => exact .app f g
    | both _ _ f g => exact .both f g
    | left _ f => exact .left f
    | right _ f => exact .right f
    | conv _ r f => exact .conv f r (unrestricted _)

theorem ground_iff (E : Equations) (A : Ty) :
    (∃ m, run (fun _ => True) (ground E) A = some m) ↔ Closed (Eqv E) A :=
  run_all (ground E) A

end FrontierResearch.Recognition.Curry
