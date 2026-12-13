import FrontierResearch.Compiler.Rules

namespace FrontierResearch.Compiler
open Computability
open Recognition (index termTree readTerm)

open Pat in
def common : Theory :=
  let k := var 0
  let g := var 1
  let m := var 2
  let a := var 3
  let b := var 4
  let n := var 5
  [⟨P.goal k a, [P.scope leaf m, P.typing k leaf m a]⟩,
   ⟨P.atSlot (node a g) leaf a, []⟩,
   ⟨P.atSlot (node b g) (node leaf m) a, [P.atSlot g m a]⟩,
   ⟨P.scope g (P.varTm m), [P.atSlot g m a]⟩,
   ⟨P.scope g (P.lam m), [P.scope (node leaf g) m]⟩,
   ⟨P.scope g (P.app m n), [P.scope g m, P.scope g n]⟩,
   ⟨P.typing k g (P.varTm m) a, [P.atSlot g m a, P.legal a]⟩,
   ⟨P.typing k g (P.lam m) (P.arr a b), [P.legal a, P.typing k (node a g) m b]⟩,
   ⟨P.typing k g (P.app m n) b, [P.typing k g m (P.arr a b), P.typing k g n a]⟩,
   ⟨P.typing k g m (P.meet a b), [P.typing k g m a, P.typing k g m b]⟩]

open Pat in
def projections : Theory :=
  let j := P.typing (var 0) (var 1) (var 2)
  let src := j (P.meet (var 3) (var 4))
  [⟨j (var 3), [src]⟩, ⟨j (var 4), [src]⟩]

open Pat in
def conversions : Theory :=
  let j := P.typing (var 0) (var 1) (var 2)
  [⟨j (var 4), [j (var 3), P.convert (var 0) (var 3) (var 4), P.legal (var 4)]⟩]

open Pat in
def ordered (s : Rules.Sys) (top : Tree) : Theory :=
  let j := P.typing (var 0) (var 1) (var 2)
  [⟨j (var 4), [j (var 3), P.below (var 3) (var 4)]⟩] ++
  whenTrue (Rules.Universal s) [⟨j (quote top), []⟩]

variable {α : Type} {M : Model}

structure Basic (S : Meaning α) : Prop where
  var : ∀ {k Γ i A}, Γ[i]? = some A → S.allowed A → S.has k Γ (.var i) A
  lam : ∀ {k a Γ m b}, S.allowed (S.read a) → S.has k (S.read a :: Γ) m (S.read b) →
    S.has k Γ (.lam m) (S.read (arr a b))
  app : ∀ {k a b Γ m n}, S.has k Γ m (S.read (arr a b)) → S.has k Γ n (S.read a) →
    S.has k Γ (.app m n) (S.read b)
  both : ∀ {k a b Γ m}, S.has k Γ m (S.read a) → S.has k Γ m (S.read b) →
    S.has k Γ m (S.read (meet a b))

theorem common_sound (S : Meaning α) (h : Basic S) : Models S.interpret common := by
  simp only [common, models_cons, models_nil, and_true, Valid, Require]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ z d => ⟨_,z,d⟩
  · exact fun _ => rfl
  · exact fun _ d => d
  · intro v d
    have e : (ctx S.read (v 1))[index (v 2)]? = some (S.read (v 3)) := d
    exact (List.getElem?_eq_some_iff.mp e).choose
  · exact fun _ z => z
  · exact fun _ f g => ⟨f,g⟩
  · exact fun _ e a => h.var e a
  · exact fun v a d => h.lam (a := v 3) (b := v 4) a d
  · exact fun v f g => h.app (a := v 3) (b := v 4) f g
  · exact fun v f g => h.both (a := v 3) (b := v 4) f g

theorem projections_sound (S : Meaning α)
    (h : ∀ {k Γ m} a b, S.has k Γ m (S.read (meet a b)) →
      S.has k Γ m (S.read a) ∧ S.has k Γ m (S.read b)) :
    Models S.interpret projections := by
  simp only [projections, models_cons, models_nil, and_true, Valid, Require]
  exact ⟨fun v d => (h (v 3) (v 4) d).1, fun v d => (h (v 3) (v 4) d).2⟩

theorem conversions_sound (S : Meaning α)
    (h : ∀ {k Γ m a b}, S.has k Γ m a → S.conversion k a b → S.allowed b → S.has k Γ m b) :
    Models S.interpret conversions := by
  simp only [conversions, models_cons, models_nil, and_true, Valid, Require]
  exact fun _ d e l => h d e l

theorem ordered_sound (S : Meaning α) (s : Rules.Sys) (t : Tree)
    (sub : ∀ {k Γ m a b}, S.has k Γ m a → S.order a b → S.has k Γ m b)
    (any : ∀ {k Γ m}, Rules.Universal s → S.has k Γ m (S.read t)) :
    Models S.interpret (ordered s t) := by
  simp only [ordered, models_append, models_cons, models_nil, and_true, models_when,
    Valid, Require, P.typing, P.tag, Pat.eval, eval_quote]
  exact ⟨fun _ d e => sub d e, fun u _ => any u⟩

/-- Proving completeness against *any* model allows rule sets to be combined
    without repeating a weakening proof at each constructor. -/
structure Build (M : Model) : Prop where
  finish : ∀ {k m a}, M (scope .leaf m) → M (typing k .leaf m a) → M (goal k a)
  here : ∀ g a, M (atSlot (.node a g) .leaf a)
  there : ∀ {g i a} b, M (atSlot g i a) → M (atSlot (.node b g) (.node .leaf i) a)
  index : ∀ {g i a}, M (atSlot g i a) → M (scope g (.node .leaf i))
  body : ∀ {g m}, M (scope (.node .leaf g) m) → M (scope g (.node (.node .leaf .leaf) m))
  use : ∀ {g m n}, M (scope g m) → M (scope g n) → M (scope g (.node (.node (.node .leaf .leaf) m) n))
  var : ∀ {k g i a}, M (atSlot g i a) → M (legal a) → M (typing k g (.node .leaf i) a)
  lam : ∀ {k g m a b}, M (legal a) → M (typing k (.node a g) m b) →
    M (typing k g (.node (.node .leaf .leaf) m) (arr a b))
  app : ∀ {k g m a b n}, M (typing k g m (arr a b)) → M (typing k g n a) →
    M (typing k g (.node (.node (.node .leaf .leaf) m) n) b)
  both : ∀ {k g m a b}, M (typing k g m a) → M (typing k g m b) → M (typing k g m (meet a b))

theorem build (h : Models M common) : Build M := by
  simp only [common, models_cons, models_nil, and_true, Valid, Require] at h
  obtain ⟨fin,hd,tl,idx,bdy,applyTm,v,l,a,b⟩ := h
  exact {
    finish := fun {k m x} => fin (bind [k,.leaf,m,x])
    here := fun g x => hd (bind [.leaf,g,.leaf,x])
    there := fun {g i x} y => tl (bind [.leaf,g,i,x,y])
    index := fun {g i x} => idx (bind [.leaf,g,i,x])
    body := fun {g m} => bdy (bind [.leaf,g,m])
    use := fun {g m n} => applyTm (bind [.leaf,g,m,.leaf,.leaf,n])
    var := fun {k g i x} => v (bind [k,g,i,x])
    lam := fun {k g m x y} => l (bind [k,g,m,x,y])
    app := fun {k g m x y n} => a (bind [k,g,m,x,y,n])
    both := fun {k g m x y} => b (bind [k,g,m,x,y]) }

theorem Build.lookup (h : Build M) (code : α → Tree) {Γ : List α} {i A}
    (e : Γ[i]? = some A) : M (atSlot (pack code Γ) (numeral i) (code A)) := by
  induction Γ generalizing i with
  | nil => simp at e
  | cons x xs ih =>
    cases i with
    | zero =>
      have : x = A := by simpa using e
      subst x
      exact h.here _ _
    | succ i => exact h.there (code x) (ih (i := i) e)

theorem Build.closed (h : Build M) {n m} (e : Rules.Scoped n m) :
    M (scope (numeral n) (termTree m)) := by
  induction m generalizing n with
  | var i =>
    have get (k i : Nat) (u : i < k) : M (atSlot (numeral k) (numeral i) .leaf) := by
      induction k generalizing i with
      | zero => omega
      | succ k ih =>
        cases i with
        | zero => exact h.here _ _
        | succ i => exact h.there _ (ih i (by omega))
    exact h.index (get n i e)
  | lam m ih => exact h.body (ih (n := n+1) e)
  | app m x f g => exact h.use (f e.1) (g e.2)

theorem project {k g m a b} (h : Models M projections) (d : M (typing k g m (meet a b))) :
    M (typing k g m a) ∧ M (typing k g m b) := by
  simp only [projections, models_cons, models_nil, and_true, Valid, Require] at h
  let v := bind [k,g,m,a,b]
  exact ⟨h.1 v d,h.2 v d⟩

theorem changeType {k g m a b} (h : Models M conversions) (d : M (typing k g m a))
    (e : M (convert k a b)) (l : M (legal b)) : M (typing k g m b) := by
  simp only [conversions, models_cons, models_nil, and_true, Valid, Require] at h
  exact h (bind [k,g,m,a,b]) d e l

theorem subsume {s t k g m a b} (h : Models M (ordered s t)) (d : M (typing k g m a))
    (e : M (below a b)) : M (typing k g m b) := by
  simp only [ordered, models_append, models_cons, models_nil, and_true, Valid, Require] at h
  exact h.1 (bind [k,g,m,a,b]) d e

theorem universal {s t k g m} (h : Models M (ordered s t))
    (u : Rules.Universal s) : M (typing k g m t) := by
  simp only [ordered, models_append, models_when, models_cons, models_nil, and_true,
    Valid, Require, P.typing, P.tag, Pat.eval, eval_quote] at h
  exact h.2 u (bind [k,g,m])

end FrontierResearch.Compiler
