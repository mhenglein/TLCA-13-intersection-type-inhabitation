namespace FrontierResearch.Family

/-- The model extracted from a failed typing only needs these three operations. -/
structure Ops (D : Type) where
  cap : D → D → D
  cup : D → D → D
  F : D → Prop

/-- The countermodel to a typing uses the full powerset. -/
structure Game (I : Type) where
  ok : (I → Prop) → Prop
  down : ∀ {X Y : I → Prop}, (∀ i, X i → Y i) → ok Y → ok X
  dual : ∀ X : I → Prop, ok (fun i => ¬ X i) ↔ ¬ ok X

variable {I D : Type}

def Ops.sets (accept : (I → Prop) → Prop) : Ops (I → Prop) where
  cap X Y i := X i ∧ Y i
  cup X Y i := X i ∨ Y i
  F := accept

def Game.ops (g : Game I) := Ops.sets g.ok

theorem Game.reject (g : Game I) : ¬ g.ok (fun _ => True) := by
  intro h
  exact (g.dual _).mp (g.down (fun _ _ => True.intro) h) h

structure Params (D : Type) where
  L : D
  R : D
  E : D
  Dg : D
  H : D

def point (o : Ops D) (p : Params D) (x : D) : Prop :=
  ¬ o.F (o.cup p.E (o.cap x p.L)) ∧ ¬ o.F (o.cup p.E (o.cap x p.R)) ∧
  o.F (o.cup p.Dg (o.cap x (o.cup p.L p.R)))

def edge (o : Ops D) (p : Params D) (x y : D) : Prop :=
  o.F (o.cup p.H (o.cup (o.cap x p.L) (o.cap y p.R)))

/-- Extra marker bits can give several representatives of the same vertex. -/
def Represents {V : Type} (R : V → V → Prop) (g : Game I) (p : Params (I → Prop)) :=
  ∃ f : {x // point g.ops p x} → V, (∀ v, ∃ x, f x = v) ∧
    ∀ x y, edge g.ops p x.val y.val ↔ R (f x) (f y)

end FrontierResearch.Family
