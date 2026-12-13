import FrontierResearch.Computability.Syntax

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

/- Labels are unary. In the three indexed systems, w, phi and top
   have labels 0, 1 and 2. In Curry syntax every Nat is an atom. -/
def atom (i : Nat) := node leaf (numeral i)
def arr (a b : Tree) := node (numeral 1) (node a b)
def meet (a b : Tree) := node (numeral 2) (node a b)

variable {s : Rules.Sys}
def tyCode : Rules.Ty s → Tree
  | .w => atom 0
  | .phi _ => atom 1
  | .top _ => atom 2
  | .arr a b => arr (tyCode a) (tyCode b)
  | .meet a b => meet (tyCode a) (tyCode b)

def rawCode : Recursive.Syntax.Ty → Tree
  | .atom i => atom i
  | .arr a b => arr (rawCode a) (rawCode b)
  | .meet a b => meet (rawCode a) (rawCode b)

theorem ty_inj : Function.Injective (tyCode (s := s)) := by
  intro a
  induction a <;> intro b e <;> cases b <;>
    simp [tyCode,atom,arr,meet,numeral] at e <;> first | rfl | (congr 1 <;> solve_by_elim [e.1,e.2])

theorem raw_inj : Function.Injective rawCode := by
  intro a
  induction a <;> intro b e <;> cases b <;>
    simp [rawCode,atom,arr,meet,numeral] at e
  · exact congrArg _ (numeral_injective e)
  all_goals congr 1 <;> solve_by_elim [e.1,e.2]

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

theorem raw_render (A : Rules.Ty .HL) :
    render (atom 0) (atom 1) A = rawCode (TwoNames.write A) := by
  induction A with
  | top h => cases h
  | _ => simp_all [render,rawCode,TwoNames.write,TwoNames.a,TwoNames.b]

theorem one_render (i : Nat) (A : Rules.Ty .HL) :
    render (rawCode (OneAtom.encode i TwoNames.a)) (rawCode (OneAtom.encode i TwoNames.b)) A =
      rawCode (OneAtom.encode i (TwoNames.write A)) := by
  induction A with
  | top h => cases h
  | w | phi => rfl
  | arr _ _ h k | meet _ _ h k => simp only [render,TwoNames.write,OneAtom.encode,rawCode,h,k]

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

theorem raw_run (A : NatDyad) :
    Eval (typeProg (atom 0) (atom 1)) (dyCode A) (rawCode (TwoNames.target A.closed)) := by
  rw [TwoNames.target,← raw_render]
  exact compiled hl _ _ _

def oneProg (i : Nat) :=
  typeProg (rawCode (OneAtom.encode i TwoNames.a)) (rawCode (OneAtom.encode i TwoNames.b))

theorem one_run (i : Nat) (A : NatDyad) :
    Eval (oneProg i) (dyCode A) (rawCode (TwoNames.one i A.closed)) := by
  rw [TwoNames.one,TwoNames.target,← one_render]
  exact compiled hl _ _ _

end FrontierResearch.Computability
