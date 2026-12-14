import FrontierResearch.Computability.Codes
import FrontierResearch.Computability.Syntax
import FrontierResearch.Family.Translation

namespace FrontierResearch.Computability
open Tree Family Family.Closure

/- An unbounded all-false suffix needs no storage. -/
inductive Bits : Tree → (Nat → Bool) → Prop where
  | nil : Bits leaf (fun _ => false)
  | cons (b : Bool) {x ρ} : Bits x ρ → Bits (node (bit b) x) (env true ρ b)

def lookupStep : Prog :=
  let t := left second
  let i := right second
  ifLeaf t (Computability.const leaf) (ifLeaf i (left t) (again (pair (right t) (right i))))

variable {x t p q : Tree} {ρ : Nat → Bool}

theorem lookup_run (h : Bits t ρ) (i : Nat) :
    Eval lookupStep (node lookupStep (node t (numeral i))) (bit (ρ i)) := by
  induction h generalizing i with
  | nil => exact .ifLeaf_yes (Eval.second ..).l (.const ..)
  | cons b _ ih =>
    cases i with
    | zero => exact .ifLeaf_no (Eval.second ..).l (.ifLeaf_yes (Eval.second ..).r (Eval.second ..).l.l)
    | succ i =>
      exact .ifLeaf_no (Eval.second ..).l (.ifLeaf_no (Eval.second ..).r
        (((Eval.second ..).l.r.pair (Eval.second ..).r.r).call (ih i)))

def exStep : Prog :=
  let v := left second
  let e := right second
  let a := again (pair v (left (right e)))
  let b := again (pair v (right (right e)))
  ifLeaf (left e) (compose (start lookupStep) (pair v (right e)))
    (ifLeaf (right (left e)) (ifLeaf a (Computability.const leaf) b) (ifLeaf a b (Computability.const (bit true))))

theorem Eval.andB {i j : Bool} (a : Eval p x (bit i)) (b : Eval q x (bit j)) :
    Eval (ifLeaf p (Computability.const leaf) q) x (bit (i && j)) := by
  cases i
  · exact .ifLeaf_yes a (.const ..)
  · simpa using (Eval.ifLeaf_no (yes := Computability.const leaf) a b)

theorem Eval.orB {i j : Bool} (a : Eval p x (bit i)) (b : Eval q x (bit j)) :
    Eval (ifLeaf p q (Computability.const (bit true))) x (bit (i || j)) := by
  cases i
  · simpa using (Eval.ifLeaf_yes (no := Computability.const (bit true)) a b)
  · exact .ifLeaf_no a (.const ..)

theorem ex_run (h : Bits t ρ) (e : Expr) :
    Eval exStep (node exStep (node t (exCode e))) (bit (e.val bits ρ)) := by
  induction e with
  | var i =>
    exact .ifLeaf_yes (Eval.second ..).r.l
      (.compose (.pair (Eval.second ..).l (Eval.second ..).r.r) (lookup_run h i).start)
  | cap a b ia ib =>
    have k := Eval.second exStep (node t (node (numeral 1) (node (exCode a) (exCode b))))
    exact .ifLeaf_no k.r.l (.ifLeaf_yes k.r.l.r
      (((k.l.pair k.r.r.l).call ia).andB ((k.l.pair k.r.r.r).call ib)))
  | cup a b ia ib =>
    have k := Eval.second exStep (node t (node (numeral 2) (node (exCode a) (exCode b))))
    exact .ifLeaf_no k.r.l (.ifLeaf_no k.r.l.r
      (((k.l.pair k.r.r.l).call ia).orB ((k.l.pair k.r.r.r).call ib)))

variable {s : Rules.Sys}

/- During translation we can replace the two atom codes by any two
   fixed trees. This also computes the one-name substitution. -/
def render (w f : Tree) : Rules.Ty s → Tree
  | .w => w
  | .phi _ => f
  | .top _ => atom 2
  | .arr a b => arr (render w f a) (render w f b)
  | .meet a b => meet (render w f a) (render w f b)

theorem base_render (A : Rules.Ty s) : render (atom 0) (atom 1) A = tyCode A := by
  induction A <;> simp [render,tyCode, *]

def update (b : Bool) (v flag : Prog) :=
  ifLeaf flag v (pair (const (bit b)) v)

def typedStep (w f : Tree) : Prog :=
  let v := left second
  let e := right second
  let flag := right (left e)
  let branch := fun b =>
    let t := update b v flag
    let a := again (pair t (left (right e)))
    let c := again (pair t (right (right e)))
    makeCap a (makeCap c (const w))
  ifLeaf (left e)
    (ifLeaf (compose (start exStep) (pair v (right e))) (const f) (const w))
    (makeCup (branch true) (branch false))

theorem updated {bind : Bool} (h : Bits t ρ) (b : Bool) (v : Eval p x t)
    (k : Eval q x (bit bind)) :
    ∃ t', Bits t' (env bind ρ b) ∧ Eval (update b p q) x t' := by
  cases bind
  · exact ⟨t,h,.ifLeaf_yes k v⟩
  · exact ⟨_,.cons b h,.ifLeaf_no k (.pair (.const ..) v)⟩

theorem Eval.arrow {a b : Tree} (l : Eval p x a) (r : Eval q x b) :
    Eval (makeCap p q) x (arr a b) := .pair (.const ..) (.pair l r)

theorem Eval.inter {a b : Tree} (l : Eval p x a) (r : Eval q x b) :
    Eval (makeCup p q) x (meet a b) := .pair (.const ..) (.pair l r)

theorem type_run (z : Kit s) (w f : Tree) (h : Bits t ρ) (A : Form) :
    Eval (typedStep w f) (node (typedStep w f) (node t (foCode A)))
      (render w f (A.ty z ρ)) := by
  induction A generalizing t ρ with
  | test e =>
    have k := Eval.second (typedStep w f) (node t (node leaf (exCode e)))
    have r := Eval.compose (k.l.pair k.r.r) (ex_run h e).start
    apply Eval.ifLeaf_yes k.r.l
    rw [Form.ty]
    cases he : e.val bits ρ
    · rw [he] at r
      exact .ifLeaf_yes r (.const ..)
    · rw [he] at r
      exact .ifLeaf_no r (.const ..)
  | gate bind a b ia ib =>
    have k := Eval.second (typedStep w f)
      (node t (node (node leaf (bit bind)) (node (foCode a) (foCode b))))
    obtain ⟨u,hu,eu⟩ := updated h true k.l k.r.l.r
    obtain ⟨v,hv,ev⟩ := updated h false k.l k.r.l.r
    have branch := fun {y m : Tree} {σ : Nat → Bool} (hy : Bits y σ)
        (e : Eval m (node (typedStep w f) (node t (foCode (.gate bind a b)))) y) =>
      ((e.pair k.r.r.l).call (ia hy)).arrow
        (((e.pair k.r.r.r).call (ib hy)).arrow (Eval.const w _))
    exact .ifLeaf_no k.r.l ((branch hu eu).inter (branch hv ev))

def typeProg (w f : Tree) :=
  let formula := compose counterP closing
  let body := compose (start (typedStep w f)) (pair (const leaf) formula)
  makeCap body (const w)

theorem compiled (z : Kit s) (w f : Tree) (A : NatDyad) :
    Eval (typeProg w f) (dyCode A) (render w f (problem z A.closed)) := by
  have e := (closed_run A).compose (counter_run A.closed)
  have b := (type_run z w f .nil A.closed.counter).start
  exact ((Eval.pair (.const ..) e).compose b).arrow (.const ..)

theorem family_run (z : Kit s) (A : NatDyad) :
    Eval (typeProg (atom 0) (atom 1)) (dyCode A) (tyCode (problem z A.closed)) := by
  rw [← base_render]
  exact compiled z _ _ _

/-- The same program emits the same type tree in all three systems. -/
theorem family_code {t : Rules.Sys} (z : Kit s) (y : Kit t) (A : NatDyad) :
    tyCode (problem z A.closed) = tyCode (problem y A.closed) :=
  eval_deterministic (family_run z A) (family_run y A)

end FrontierResearch.Computability
