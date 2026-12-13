import FrontierResearch.Recognition.Results

namespace FrontierResearch.Recognition.Extended
open Computability Tree Recursive.Syntax Extensions
open Rules (Sys Tm Universal Scoped)
open Curry (read read_raw Conversion)

variable {s : Sys} {R : OneAtom.Relation} {A B : Ty} {Γ : Ctx} {m : Tm}

instance (s : Sys) : DecidablePred (letter s) := fun _ => by
  unfold letter
  infer_instance

instance (s : Sys) (A : Ty) : Decidable (Legal s A) :=
  decidable_of_iff _ (Curry.allowed_iff (p := letter s) A)

structure Bound (s : Sys) where
  lo : Ty
  hi : Ty
  why : Extensions.Order s lo hi

def basic (s : Sys) (i : Nat) (a b c : Ty) : Option (Bound s) :=
  match i with
  | 0 => if h : Legal s a then some ⟨a,a,.refl h⟩ else none
  | 1 => if h : Legal s a ∧ Legal s b then some ⟨.meet a b,a,.left h.1 h.2⟩ else none
  | 2 => if h : Legal s a ∧ Legal s b then some ⟨.meet a b,b,.right h.1 h.2⟩ else none
  | 3 => if h : Legal s a ∧ Legal s b ∧ Legal s c then
      some ⟨.meet (.arr a b) (.arr a c),.arr a (.meet b c),.dist h.1 h.2.1 h.2.2⟩ else none
  | _ => if h : Universal s ∧ Legal s a then some ⟨a,.atom 4,.greatest h.1 h.2⟩ else none

/-- Order on the enlarged alphabet. Only the base branch imports the old laws. -/
def bound (s : Sys) : Tree → Option (Bound s)
  | node leaf (node i (node a (node b c))) => basic s (index i) (read a) (read b) (read c)
  | node (node i a) b => do
      if index i = 0 then
        let e ← order s a
        return ⟨old e.src,old e.dst,.base e.why⟩
      let x ← bound s a
      let y ← bound s b
      match index i with
      | 1 => if h : x.hi = y.lo then some ⟨x.lo,y.hi,.trans (h ▸ x.why) y.why⟩ else none
      | 2 => if h : x.lo = y.lo then some ⟨x.lo,.meet x.hi y.hi,.pair x.why (h.symm ▸ y.why)⟩ else none
      | _ => some ⟨.arr x.hi y.lo,.arr x.lo y.hi,.variance x.why y.why⟩
  | _ => none

theorem bound_complete (d : Extensions.Order s A B) :
    ∃ t, bound s t = some ⟨A,B,d⟩ := by
  induction d with
  | base e =>
    obtain ⟨t,h⟩ := order_complete e
    exact ⟨fork 0 t leaf, by simp [fork,bound,h]⟩
  | @refl a h => exact ⟨basis 0 (rawCode a),by simp [basis,bound,basic,h]⟩
  | @left a b h k => exact ⟨basis 1 (rawCode a) (rawCode b),by simp [basis,bound,basic,h,k]⟩
  | @right a b h k => exact ⟨basis 2 (rawCode a) (rawCode b),by simp [basis,bound,basic,h,k]⟩
  | @dist a b c h k l => exact ⟨basis 3 (rawCode a) (rawCode b) (rawCode c),by
      simp [basis,bound,basic,h,k,l]⟩
  | @greatest a h k => exact ⟨basis 4 (rawCode a),by simp [basis,bound,basic,h,k]⟩
  | trans _ _ f g =>
    obtain ⟨x,h⟩ := f
    obtain ⟨y,k⟩ := g
    exact ⟨fork 1 x y,by simp [fork,bound,h,k]⟩
  | pair _ _ f g =>
    obtain ⟨x,h⟩ := f
    obtain ⟨y,k⟩ := g
    exact ⟨fork 2 x y,by simp [fork,bound,h,k]⟩
  | variance _ _ f g =>
    obtain ⟨x,h⟩ := f
    obtain ⟨y,k⟩ := g
    exact ⟨fork 3 x y,by simp [fork,bound,h,k]⟩

structure Line (s : Sys) (R : OneAtom.Relation) (Γ : Ctx) where
  term : Tm
  type : Ty
  why : Has s R Γ term type

def lookup (s : Sys) (R : OneAtom.Relation) (Γ : Ctx) (i : Nat) (a : Ty) :
    Option (Line s R Γ) :=
  if h : Γ[i]? = some a ∧ Legal s a then some ⟨.var i,a,.var h.1 h.2⟩ else none

def application (f x : Line s R Γ) : Option (Line s R Γ) :=
  match f with
  | ⟨n,.arr a b,d⟩ =>
    if h : x.type = a then some ⟨.app n x.term,b,.app d (h ▸ x.why)⟩ else none
  | _ => none

def abstractLine (a : Ty) (x : Line s R (a :: Γ)) : Option (Line s R Γ) :=
  if h : Legal s a then some ⟨.lam x.term,.arr a x.type,.lam h x.why⟩ else none

def verify (s : Sys) (c : Conversion R) (Γ : Ctx) : Tree → Option (Line s R Γ)
  | node (node i a) b =>
    match index i with
    | 0 => lookup s R Γ (index a) (read b)
    | 1 => (verify s c (read a :: Γ) b).bind (abstractLine (read a))
    | 2 => do application (← verify s c Γ a) (← verify s c Γ b)
    | 3 => do
      let x ← verify s c Γ a
      let y ← verify s c Γ b
      if h : y.term = x.term then some ⟨x.term,.meet x.type y.type,.both x.why (h ▸ y.why)⟩
      else none
    | 4 => do
      let x ← verify s c Γ a
      let e ← bound s b
      if h : x.type = e.lo then some ⟨x.term,e.hi,.sub (h ▸ x.why) e.why⟩ else none
    | 5 => if h : Universal s then some ⟨readTerm a,.atom 4,.any h⟩ else none
    | _ => match b with
      | node t cert => do
        let x ← verify s c Γ a
        if h : Legal s (read t) ∧ c.test x.type (read t) cert then
          some ⟨x.term,read t,.conv x.why ((c.correct _ _).mp ⟨_,h.2⟩) h.1⟩
        else none
      | _ => none
  | _ => none

theorem verify_complete (c : Conversion R) (d : Has s R Γ m A) :
    ∃ t, verify s c Γ t = some ⟨m,A,d⟩ := by
  induction d with
  | @var _ i a h l => exact ⟨fork 0 (numeral i) (rawCode a),by simp [fork,verify,lookup,h,l]⟩
  | @lam a _ _ _ l _ f =>
    obtain ⟨t,h⟩ := f
    exact ⟨fork 1 (rawCode a) t, by
      simp only [fork, verify, index_numeral]
      rw [read_raw, h]
      simp [abstractLine,l]⟩
  | app _ _ f g =>
    obtain ⟨x,h⟩ := f
    obtain ⟨y,k⟩ := g
    exact ⟨fork 2 x y,by simp [fork,verify,h,k,application]⟩
  | both _ _ f g =>
    obtain ⟨x,h⟩ := f
    obtain ⟨y,k⟩ := g
    exact ⟨fork 3 x y,by simp [fork,verify,h,k]⟩
  | sub _ e f =>
    obtain ⟨x,h⟩ := f
    obtain ⟨y,k⟩ := bound_complete e
    exact ⟨fork 4 x y,by simp [fork,verify,h,k]⟩
  | @any _ n u => exact ⟨fork 5 (termTree n) leaf,by simp [fork,verify,u]⟩
  | @conv _ _ _ b _ r l f =>
    obtain ⟨x,h⟩ := f
    obtain ⟨y,k⟩ := (c.correct _ _).mpr r
    exact ⟨fork 6 x (node (rawCode b) y),by simp [fork,verify,h,k,l]⟩

def attempt (s : Sys) (c : Conversion R) (A : Ty) (n : Nat) := do
  let x ← verify s c [] (sample n)
  if x.type = A ∧ closedAt 0 x.term then some x.term else none

theorem attempts_iff (s : Sys) (c : Conversion R) (A : Ty) (m : Tm) :
    (∃ n, attempt s c A n = some m) ↔ Scoped 0 m ∧ Has s R [] m A := by
  constructor
  · rintro ⟨n,h⟩
    cases e : verify s c [] (sample n) with
    | none => simp [attempt,e] at h
    | some x =>
      simp [attempt,e] at h
      obtain ⟨⟨rfl,h⟩,rfl⟩ := h
      exact ⟨h,x.why⟩
  · rintro ⟨z,d⟩
    obtain ⟨t,h⟩ := verify_complete c d
    obtain ⟨n,rfl⟩ := sample_surj t
    exact ⟨n,by simp [attempt,h,z]⟩

def run (s : Sys) (c : Conversion R) (A : Ty) := firstHit (attempt s c A) 0

theorem run_sound (s : Sys) (c : Conversion R) (h : run s c A = some m) :
    Scoped 0 m ∧ Has s R [] m A :=
  (attempts_iff s c A m).mp (firstHit_sound _ _ _ h)

theorem run_iff (s : Sys) (c : Conversion R) (A : Ty) :
    (∃ m, run s c A = some m) ↔ Inhab s R A := by
  constructor
  · rintro ⟨m,h⟩
    exact ⟨m,run_sound s c h⟩
  · rintro ⟨m,h⟩
    obtain ⟨n,e⟩ := (attempts_iff s c A m).mpr h
    exact (firstHit_iff _).mpr ⟨n,m,e⟩

theorem controls :
    let c := Curry.ground TwoNames.equations
    let t := fork 5 (termTree Rules.ident) leaf
    (verify .CDZ c [] t).map Line.term = some Rules.ident ∧ verify .HL c [] t = none ∧
    (bound .HL (basis 0 (rawCode TwoNames.a))).isSome = true ∧
    bound .Sc (basis 0 (rawCode (.atom 3))) = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end FrontierResearch.Recognition.Extended
