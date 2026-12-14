import FrontierResearch.Family.Compile

/-! Full typing on a mask formula reduces to bare typing with one fixed assumption. -/
namespace FrontierResearch.Family.Synchronized
open Rules Ty Sys

/-- A finite decision tree reading bits of a stream. -/
inductive Local {D : Type} : (Row → D) → Prop where
  | const (d : D) : Local (fun _ => d)
  | split (j : Nat) {a b} : Local a → Local b → Local (fun r => if r j then a r else b r)

theorem branch {D E F : Type} {x : Row → D} {y : Row → E}
    (a : Local x) (b : Local y) (op : D → E → F) : Local (fun r => op (x r) (y r)) := by
  induction a with
  | const d =>
    induction b with
    | const e => exact .const _
    | split j _ _ u v => simpa only [apply_ite] using Local.split j u v
  | @split j m n _ _ u v =>
    have e : (fun r : Row => op (if r j then m r else n r) (y r)) =
        fun r => if r j then op (m r) (y r) else op (n r) (y r) := by
      funext r; split <;> rfl
    rw [e]
    exact .split j u v

def trees : Choices Row where
  mem := Local
  const := .const
  map h f := branch h (.const ()) (fun x _ => f x)
  pair h k := branch h k Prod.mk

theorem localMask (x : Mask) : Local x.run := by
  induction x with
  | bit b => exact .const b
  | var j =>
    have e : (Mask.var j).run = (fun r => if r j then true else false) := by
      funext r; cases h : r j <;> simp [Mask.run,h]
    rw [e]
    exact .split j (.const true) (.const false)
  | cap _ _ a b => exact branch a b (· && ·)
  | cup _ _ a b => exact branch a b (· || ·)

/-- Even coordinates give the original bits, odd ones their complements.
    This changes only the reading of the enumerated cells. -/
def signed : Axes where
  read r j := if j % 2 = 0 then r (j / 2) else !r (j / 2)
  finite j := combine (fun b (_ : Unit) => if j % 2 = 0 then b else !b)
    (Mask.var (j / 2)).small (small_const ())

theorem encode {x : Row → Bool} (a : Local x) : ∃ m : Mask, ∀ r, m.run (signed.read r) = x r := by
  induction a with
  | const b => exact ⟨.bit b,fun _ => rfl⟩
  | split j _ _ u v =>
    obtain ⟨m,h⟩ := u
    obtain ⟨n,k⟩ := v
    refine ⟨.cup (.cap (.var (2*j)) m) (.cap (.var (2*j+1)) n),fun r => ?_⟩
    have p : signed.read r (2*j) = r j := by simp [signed]
    have q : signed.read r (2*j+1) = !r j := by
      simp only [signed, show (2*j+1)%2 ≠ 0 by omega, ↓reduceIte,show (2*j+1)/2 = j by omega]
    cases t : r j <;> simp [Mask.run,h,k,p,q,t]

variable {s : Sys} (z : Kit s)

def base := meet (phi z.p) (meet (arr w w) (meet (arr w (phi z.p)) (arr (phi z.p) (phi z.p))))

def pairInput (X : Ty s) := arr X (arr X w)

def folds := meet (arr (pairInput (phi z.p)) w) (arr (pairInput w) (phi z.p))

/-- The extra meet implements the two folds for φ padding. -/
def seed (extra : Bool) := if extra then meet (base z) (folds z) else base z

def ordinary : Sys → Bool
  | HL | CDZ => true
  | _ => false

theorem padding : z.U = phi z.p → ordinary s = true := by
  intro p
  cases s with
  | HL | CDZ => rfl
  | HR => exact (z.h rfl).elim
  | Sc => exact (z.p rfl).elim
  | DHM => cases p.symm.trans (z.universal trivial (.inr rfl))

def basis (extra : Bool) (A : Form) := [A.ty z (fun _ => false),seed z extra]

def close (m : Tm) := Tm.app (.lam (.lam m)) ident

theorem identity_seed {b} (e : b = true → ordinary s = true) : Has [] ident (seed z b) := by
  have t : Has [] ident (base z) :=
    .both (identity_phi [] _) (.both (identity [] w)
      (.both (.lam (.sub (.var rfl) (.wPhi z.p))) (identity [] _)))
  cases b with
  | false => exact t
  | true =>
    have a : s = HL ∨ s = CDZ := by
      have k := e rfl
      cases s <;> simp [ordinary] at *
    exact .both t (.both (.lam (.sub (.var rfl) (fold_low z a)))
      (.lam (.sub (.var rfl) (fold_high z))))

theorem discharge (A : Form) {b m} (e : b = true → ordinary s = true)
    (h : Bare (basis z b A) m w) : Has [] (close m) (target z A) :=
  .app (.lam (.lam h.has)) (identity_seed z e)

open Classical in
noncomputable def atomsOf (X : Row → Prop) : Column s :=
  fun r => if X r then w else phi z.p

/-- The operator v is common across the rows, even if each row uses
    a different projection from its type. -/
theorem model (A : Form) (h : ¬ ∃ m, Scoped 2 m ∧ Bare (basis z (ordinary s) A) m w) :
    ∃ (T : Column s → Prop) (g : Board z Row),
      g.moves = trees ∧ (∀ X, g.ok X ↔ T (atomsOf z X)) ∧
      T (fun _ => A.ty z (fun _ => false)) ∧ signed.Law z Local T := by
  classical
  let M : Matrix s := ⟨2,fun _ => basis z (ordinary s) A,fun _ => rfl,small_const _⟩
  have l : M.Lost := fun ⟨m,c,d⟩ => h ⟨m,c,d (fun _ => false)⟩
  obtain ⟨T,t,r,k,u⟩ := signed.complete z l Local localMask
  have initial : M.Solves (fun _ => seed z (ordinary s)) :=
    ⟨.var 1,Nat.lt_succ_self _,fun _ => .var rfl⟩
  have basic : M.Solves (fun _ => base z) := by
    obtain ⟨v,p,q⟩ := initial
    refine ⟨v,p,fun i => ?_⟩
    have d := q i
    unfold seed at d
    split at d
    · exact .left d
    · exact d
  have down {X Y : Row → Prop} (e : ∀ i, X i → Y i) :
      T (atomsOf z Y) → T (atomsOf z X) := by
    apply k
    rintro N ext ⟨m,c,d⟩
    obtain ⟨v,p,q⟩ := ext _ basic
    refine ⟨.app v m,⟨p,c⟩,fun i => .app ?_ (d i)⟩
    have f := Bare.right (q i)
    by_cases x : X i
    · simpa [atomsOf,x,e i x] using Bare.left f
    by_cases y : Y i
    · simpa [atomsOf,x,y] using Bare.left (Bare.right f)
    · simpa [atomsOf,x,y] using Bare.right (Bare.right f)
  have empty : T (atomsOf z (fun _ => False)) := by
    unfold atomsOf
    simp only [↓reduceIte]
    obtain ⟨v,p,q⟩ := basic
    exact t _ ⟨v,p,fun i => .left (q i)⟩
  have reject : ¬ T (atomsOf z (fun _ => True)) := by unfold atomsOf; simpa using r
  have flip (a : z.U = phi z.p) (X : Row → Prop) (hx : Local X)
      (bad : ¬ T (atomsOf z X)) : T (atomsOf z (fun i => ¬ X i)) := by
    obtain ⟨x,p⟩ := encode (trees.map hx (fun v => decide v))
    let C := Cell.atom x
    have f : (C.run z ∘ signed.read) = atomsOf z X := by
      funext i; simp [C,Cell.run,p,atomsOf]
    have g : T ((Cell.gate C C C C).run z ∘ signed.read) := by
      apply (u C C C C).mpr
      intro y _ b
      apply bad
      rw [← f]
      simpa only [ite_self,Function.comp_def] using b.1
    refine k _ _ ?_ g
    rintro N ext ⟨m,c,d⟩
    obtain ⟨v,b,q⟩ := ext _ initial
    refine ⟨.app v m,⟨b,c⟩,fun i => ?_⟩
    have l := q i
    rw [padding z a] at l
    have left : Bare (N.ctx i) m (pairInput (C.run z (signed.read i))) := .left (d i)
    rw [show C.run z (signed.read i) = atomsOf z X i from congrFun f i] at left
    refine .app ?_ left
    by_cases xi : X i
    · simpa [atomsOf,xi] using Bare.right (Bare.right l)
    · simpa [atomsOf,xi] using Bare.left (Bare.right l)
  exact ⟨T,⟨trees,fun X => T (atomsOf z X),down,empty,reject,flip⟩,
    rfl,fun _ => Iff.rfl,t _ ⟨.var 0,Nat.zero_lt_succ _,fun _ => .var rfl⟩,u⟩

/-- On a synchronized gate the same bit selects both arguments. -/
theorem compare {T : Column s → Prop} {g : Board z Row} (e : g.moves = trees)
    (ok : ∀ X, g.ok X ↔ T (atomsOf z X)) (law : signed.Law z Local T)
    (A : Form) {σ : Row → Nat → Bool} (a : Admissible g.moves σ) (n : Nat) (d : A.depth ≤ n) :
    Board.Check z g n (fun r => A.ty z (σ r)) ↔ T (fun r => A.ty z (σ r)) := by
  induction A generalizing σ n with
  | test x =>
    simp only [Form.ty]
    rw [Board.atoms _ (a.val x),ok]
    unfold atomsOf
    apply iff_of_eq
    apply congrArg T
    funext i
    cases h : x.val bits (σ i) <;> simp [h]
  | gate b A B ha hb =>
    cases n with
    | zero => simp [Form.depth] at d
    | succ n =>
      have v := Nat.max_le.mp (Nat.le_of_succ_le_succ d)
      rw [Board.gate a]
      have adj (j) : Local (fun r => σ r j) := by
        have u := a j
        rw [e] at u
        exact u
      obtain ⟨ρ,p⟩ := Classical.axiomOfChoice (fun j => encode (adj j))
      have run (C : Form) :
          ((C.code z T ρ).run z ∘ signed.read) = (fun r => C.ty z (σ r)) := by
        funext r; simp only [Function.comp_apply,run_code,p]
      rw [← run (.gate b A B),Form.code,law]
      have select (C : Form) (f : Row → Bool) :
          (fun r => if f r then (C.code z T (env b ρ (.bit true))).run z (signed.read r)
            else (C.code z T (env b ρ (.bit false))).run z (signed.read r)) =
          (fun r => C.ty z (env b (σ r) (f r))) := by
        funext r
        simp only [run_code, mapEnv (fun m : Mask => m.run (signed.read r)),Mask.run,p]
        cases f r <;> rfl
      apply forall_congr'
      intro f
      have eq : g.moves.mem f = Local f := by rw [e]; rfl
      rw [← eq]
      apply forall_congr'
      intro hf
      rw [select,select,ha (a.extend b hf) n v.1,hb (a.extend b hf) n v.2]

private theorem body (A : Form) (d : ∀ g : Board z Row, g.moves = trees →
    Board.Check z g (A.depth+1) (fun _ => target z A)) :
    ∃ m, Scoped 2 m ∧ Bare (basis z (ordinary s) A) m w := by
  apply Classical.byContradiction
  intro h
  obtain ⟨T,g,e,ok,t,law⟩ := model z A h
  have a : Admissible g.moves (fun _ _ => false) := fun _ => g.moves.const false
  have v := (compare z e ok law A a A.depth (Nat.le_refl _)).mpr t
  exact Board.low_false _ g (A.depth+1) ((Board.arrow (g.moves.const _)).mp (d g e) v)

/-- The only full derivation needed is the fixed typing of identity. -/
theorem basis_iff (A : Form) :
    Inhab (target z A) ↔ ∃ m, Scoped 2 m ∧ Bare (basis z (ordinary s) A) m w := by
  refine ⟨fun d => body z A (fun g _ => Board.at_rank z g d (rank_target z A)),?_⟩
  rintro ⟨m,c,d⟩
  exact ⟨close m,⟨c,Nat.zero_lt_succ _⟩,discharge z A id d⟩

/-- Completeness at one input-dependent level on streams. The
    quantifier over predicates on rows is still infinite. -/
theorem criterion (A : Form) :
    Inhab (target z A) ↔ ∀ g : Board z Row, g.moves = trees →
      Board.Check z g (A.depth+1) (fun _ => target z A) :=
  ⟨fun d g _ => Board.at_rank z g d (rank_target z A),fun h => (basis_iff z A).mpr (body z A h)⟩

/-- The prefixed type is entirely in the two-atom language of HL. -/
def prefixed (b : Bool) (A : Form) := arr (seed hl b) (target hl A)

theorem use_prefix (A : Form) {b m} (e : b = true → ordinary s = true)
    (d : Bare [] m (prefixed b A)) : Has [] (.app m ident) (target z A) := by
  have a : Bare [] m (arr (seed z b) (target z A)) := by
    cases b <;> simpa only [prefixed,seed,base,folds,pairInput,target,List.map_nil,replace,replace_ty z hl,
      Bool.false_eq_true,↓reduceIte] using d.replace w (phi z.p)
  exact .app a.has (identity_seed z e)

/-- Prepend one fixed assumption and use just the six rules. -/
theorem fixed_iff (A : Form) :
    Inhab (target z A) ↔ Plain (prefixed (ordinary s) A) := by
  constructor
  · intro d
    obtain ⟨m,c,h⟩ := (basis_iff z A).mp d
    refine ⟨.lam (.lam m),c,.lam (.lam ?_)⟩
    have t := h.replace w (phi hl.p)
    cases v : ordinary s <;> rw [v] at t <;>
      simpa only [basis,seed,base,folds,pairInput,List.map_cons,List.map_nil,replace,replace_ty hl z,
        Bool.false_eq_true,↓reduceIte] using t
  · rintro ⟨m,c,h⟩
    exact ⟨.app m ident,⟨c,Nat.zero_lt_succ _⟩,use_prefix z A id h⟩

/-- A single closed proof term works at every index supporting the required folds. -/
theorem uniform (A : Form) :
    Inhab (target z A) ↔ ∃ t, Scoped 0 t ∧ ∀ {i} (y : Kit i),
      (ordinary s = true → ordinary i = true) → Has [] t (target y A) := by
  constructor
  · intro d
    obtain ⟨m,c,h⟩ := (fixed_iff z A).mp d
    exact ⟨.app m ident,⟨c,Nat.zero_lt_succ _⟩,fun y e => use_prefix y A e h⟩
  · rintro ⟨m,c,h⟩
    exact ⟨m,c,h z id⟩

theorem common (A : Form) :
    Inhab (target dhm A) ↔ ∃ t, Scoped 0 t ∧ ∀ {i} (y : Kit i), Has [] t (target y A) := by
  constructor
  · intro d
    obtain ⟨m,c,h⟩ := (uniform dhm A).mp d
    exact ⟨m,c,fun y => h y (by simp [ordinary])⟩
  · rintro ⟨m,c,h⟩
    exact ⟨m,c,h dhm⟩

theorem transfer (A : Form) (d : Inhab (target dhm A)) : Inhab (target z A) := by
  obtain ⟨m,c,h⟩ := (common A).mp d
  exact ⟨m,c,h z⟩

end FrontierResearch.Family.Synchronized
