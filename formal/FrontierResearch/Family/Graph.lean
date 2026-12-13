import FrontierResearch.Family.Logic

namespace FrontierResearch.Family

/-- Equality-free first-order logic with one binary relation and n free slots. -/
inductive Dyad : Nat → Type where
  | rel {n} (i j : Fin n) : Dyad n
  | imp {n} (A B : Dyad n) : Dyad n
  | all {n} (A : Dyad (n+1)) : Dyad n

namespace Dyad
variable {D V W : Type} {n : Nat}

def push (x : V) (v : Fin n → V) : Fin (n+1) → V
  | ⟨0,_⟩ => x
  | ⟨i+1,h⟩ => v ⟨i,Nat.lt_of_succ_lt_succ h⟩

def sat (R : V → V → Prop) : {n : Nat} → Dyad n → (Fin n → V) → Prop
  | _, .rel i j, v => R (v i) (v j)
  | _, .imp A B, v => sat R A v → sat R B v
  | _, .all A, v => ∀ x, sat R A (push x v)

def Valid (A : Dyad 0) := ∀ (V : Type), Nonempty V → ∀ R : V → V → Prop, sat R A Fin.elim0

theorem pull {Q : W → W → Prop} {R : V → V → Prop}
    (f : W → V) (onto : ∀ v, ∃ x, f x = v) (e : ∀ x y, Q x y ↔ R (f x) (f y))
    (A : Dyad n) (v : Fin n → W) (u : Fin n → V) (h : ∀ i, f (v i) = u i) :
    sat Q A v ↔ sat R A u := by
  induction A with
  | rel i j => rw [sat,sat,e,h,h]
  | imp A B a b => rw [sat,sat,a v u h,b v u h]
  | all A a =>
    have step (x : W) : sat Q A (push x v) ↔ sat R A (push (f x) u) := by
      apply a
      rintro ⟨_|i,k⟩
      · rfl
      · exact h _
    constructor
    · intro d y
      obtain ⟨x,rfl⟩ := onto y
      exact (step x).mp (d x)
    · exact fun d x => (step x).mpr (d (f x))

/-- The five parameters sit immediately above the n variable slots. -/
def params (ρ : Nat → D) (n : Nat) : Params D :=
  ⟨ρ n,ρ (n+1),ρ (n+2),ρ (n+3),ρ (n+4)⟩

def domain (n : Nat) : Form :=
  let p := params Expr.var n
  let x := Expr.var 0
  .conj (.neg (.test (.cup p.E (.cap x p.L))))
    (.conj (.neg (.test (.cup p.E (.cap x p.R))))
      (.test (.cup p.Dg (.cap x (.cup p.L p.R)))))

def translate : {n : Nat} → Dyad n → Form
  | n, .rel i j =>
    let p := params Expr.var n
    .test (.cup p.H (.cup (.cap (.var i.val) p.L) (.cap (.var j.val) p.R)))
  | _, .imp A B => .imp A.translate B.translate
  | n, .all A => .all (.imp (domain (n+1)) A.translate)

def body (A : Dyad 0) := Form.conj (.someVal (domain 1)) (.neg A.translate)

def counter (A : Dyad 0) :=
  Form.someVal (.someVal (.someVal (.someVal (.someVal A.body))))

abbrev Rep (o : Ops D) (p : Params D) := {x // point o p x}

def relation (o : Ops D) (p : Params D) (x y : Rep o p) := edge o p x.val y.val

variable (o : Ops D)

theorem domain_iff (ρ : Nat → D) (n : Nat) :
    (domain n).holds o ρ ↔ point o (params ρ n) (ρ 0) := by
  simp only [domain,Form.conj_iff,Form.neg_iff]
  rfl

theorem translate_iff (A : Dyad n) (p : Params D) (ρ : Nat → D)
    (v : Fin n → Rep o p) (h : params ρ n = p) (u : ∀ i, ρ i.val = (v i).val) :
    A.translate.holds o ρ ↔ sat (relation o p) A v := by
  induction A generalizing ρ with
  | rel i j =>
    subst p
    change edge o (params ρ _) (ρ i.val) (ρ j.val) ↔ _
    rw [u,u]
    rfl
  | imp A B a b =>
    rw [translate,Form.imp_iff,sat,a ρ v h u,b ρ v h u]
  | @all n A a =>
    rw [translate,Form.all_iff,sat]
    have step (x : Rep o p) : A.translate.holds o (env true ρ x.val) ↔
        sat (relation o p) A (push x v) := by
      apply a (env true ρ x.val) (push x v) h
      rintro ⟨_|i,k⟩
      · rfl
      · exact u ⟨i,Nat.lt_of_succ_lt_succ k⟩
    have ok (x : D) : (domain (n+1)).holds o (env true ρ x) ↔ point o p x := by
      rw [domain_iff]
      change point o (params ρ n) x ↔ _
      rw [h]
    constructor
    · intro d x
      exact (step x).mp (Form.imp_iff.mp (d x.val) ((ok _).mpr x.property))
    · intro d x
      apply Form.imp_iff.mpr
      intro dx
      exact (step ⟨x,(ok _).mp dx⟩).mpr (d _)

def Failure (p : Params D) (A : Dyad 0) :=
  Nonempty (Rep o p) ∧ ¬ sat (relation o p) A Fin.elim0

theorem body_iff (A : Dyad 0) (ρ : Nat → D) :
    A.body.holds o ρ ↔ Failure o (params ρ 0) A := by
  rw [body,Form.conj_iff,Form.some_iff,Form.neg_iff,
    translate_iff o A (params ρ 0) ρ Fin.elim0 rfl (fun i => Fin.elim0 i)]
  apply and_congr_left'
  constructor
  · rintro ⟨x,d⟩
    exact ⟨⟨x,(domain_iff ..).mp d⟩⟩
  · rintro ⟨⟨x,d⟩⟩
    exact ⟨x,(domain_iff ..).mpr d⟩

theorem counter_iff (A : Dyad 0) (ρ : Nat → D) :
    A.counter.holds o ρ ↔ ∃ p, Failure o p A := by
  simp only [counter,Form.some_iff,body_iff]
  constructor
  · rintro ⟨h,d,e,r,l,f⟩
    exact ⟨⟨l,r,e,d,h⟩,f⟩
  · rintro ⟨⟨l,r,e,d,h⟩,f⟩
    exact ⟨h,d,e,r,l,f⟩

end Dyad
end FrontierResearch.Family
