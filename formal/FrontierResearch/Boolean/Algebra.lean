import FrontierResearch.Boolean.Sentence

universe u
namespace FrontierResearch.Boolean

/-- Huntington's eight identities, including the trivial algebra.
    See Jeřábek, Boolean algebras, Definition 1. -/
structure BA where
  El : Type u
  zero : El
  one : El
  inf : El → El → El
  sup : El → El → El
  compl : El → El
  inf_comm : ∀ x y, inf x y = inf y x
  sup_comm : ∀ x y, sup x y = sup y x
  inf_dist : ∀ x y z, inf x (sup y z) = sup (inf x y) (inf x z)
  sup_dist : ∀ x y z, sup x (inf y z) = inf (sup x y) (sup x z)
  inf_one : ∀ x, inf x one = x
  sup_zero : ∀ x, sup x zero = x
  inf_compl : ∀ x, inf x (compl x) = zero
  sup_compl : ∀ x, sup x (compl x) = one

namespace BA
variable (B : BA.{u})

def Hit (x y : B.El) := B.inf x y ≠ B.zero

/-- Cells may be zero. Coverage means no nonzero element misses them all. -/
def Part {ι : Type} (x : ι → B.El) :=
  (∀ u, u ≠ B.zero → ∃ i, B.Hit u (x i)) ∧
  ∀ i j, B.Hit (x i) (x j) → i = j

def Split {n : Nat} (p : List Nat) (x : Fin n → B.El) (y : Fin p.length → B.El) :=
  B.Part y ∧ ∀ i j, B.Hit (x i) (y j) → p.get j = i.val

end BA

/-- Interpret the existing finite test in a Boolean algebra. The number of
    current cells is explicit, even when every cell has disappeared. -/
def Formula.eval (B : BA.{u}) : Formula → {n : Nat} → (Fin n → B.El) → Prop
  | .yes, _, _ => True
  | .split p w f, _, x =>
    ∀ y : Fin p.length → B.El, B.Split p x y → ¬ ∀ k : Fin w, (f k).eval B y

def Formula.AlgebraValid (q : Formula) :=
  ∀ B : BA.{u}, B.zero ≠ B.one → q.eval B (n := 1) (fun _ => B.one)

namespace BA
variable (B : BA.{u})

def dual : BA.{u} where
  El := B.El
  zero := B.one
  one := B.zero
  inf := B.sup
  sup := B.inf
  compl := B.compl
  inf_comm := B.sup_comm
  sup_comm := B.inf_comm
  inf_dist := B.sup_dist
  sup_dist := B.inf_dist
  inf_one := B.sup_zero
  sup_zero := B.inf_one
  inf_compl := B.sup_compl
  sup_compl := B.inf_compl

def Le (x y : B.El) := B.inf x y = x

theorem inf_zero (x : B.El) : B.inf x B.zero = B.zero := by
  calc
    _ = B.sup (B.inf x B.zero) (B.inf x (B.compl x)) := by rw [B.inf_compl,B.sup_zero]
    _ = B.inf x (B.sup B.zero (B.compl x)) := (B.inf_dist ..).symm
    _ = _ := by rw [B.sup_comm,B.sup_zero,B.inf_compl]

theorem sup_one (x : B.El) : B.sup x B.one = B.one := B.dual.inf_zero x

theorem inf_self (x : B.El) : B.inf x x = x := by
  have h := B.inf_dist x x (B.compl x)
  rw [B.inf_compl,B.sup_compl,B.inf_one,B.sup_zero] at h
  exact h.symm

theorem absorb (x y : B.El) : B.inf x (B.sup x y) = x := by
  have h := B.sup_dist x B.zero y
  rw [B.inf_comm B.zero,B.inf_zero,B.sup_zero] at h
  exact h.symm

theorem sup_absorb (x y : B.El) : B.sup x (B.inf x y) = x := B.dual.absorb x y

theorem le_iff (x y : B.El) : B.Le x y ↔ B.sup x y = y := by
  constructor
  · intro h
    calc
      _ = B.sup y (B.inf y x) := by rw [B.inf_comm y,h, B.sup_comm]
      _ = _ := B.sup_absorb _ _
  · intro h
    exact (congrArg (B.inf x) h).symm.trans (B.absorb x y)

theorem le_refl (x : B.El) : B.Le x x := B.inf_self x

theorem le_first (x y : B.El) : B.Le (B.inf x y) x :=
  (B.le_iff ..).mpr ((B.sup_comm ..).trans (B.sup_absorb ..))

theorem le_last (x y : B.El) : B.Le (B.inf x y) y := by
  rw [B.inf_comm]; exact B.le_first ..

variable {B} {a b c : B.El}

theorem Le.trans (h : B.Le a b) (k : B.Le b c) : B.Le a c := by
  have f := B.inf_dist a b c
  rw [(B.le_iff ..).mp k,show B.inf a b = a from h,B.sup_absorb] at f
  exact f

theorem Le.both (h : B.Le a b) (k : B.Le a c) : B.Le a (B.inf b c) := by
  apply (B.le_iff ..).mpr
  rw [B.sup_dist,(B.le_iff ..).mp h,(B.le_iff ..).mp k]

theorem Le.antisymm (h : B.Le a b) (k : B.Le b a) : a = b :=
  (Eq.symm h).trans ((B.inf_comm ..).trans k)

theorem Le.nonzero (h : B.Le a b) (u : a ≠ B.zero) : b ≠ B.zero := by
  rintro rfl
  exact u ((Eq.symm h).trans (B.inf_zero _))

theorem Hit.symm (h : B.Hit a b) : B.Hit b a := by
  unfold Hit; rw [B.inf_comm]; exact h

theorem Hit.up (h : B.Hit a b) (e : B.Le b c) : B.Hit a c :=
  ((B.le_first a b).both ((B.le_last a b).trans e)).nonzero h

theorem Hit.left (h : B.Hit a b) : a ≠ B.zero := (B.le_first a b).nonzero h

theorem Hit.right (h : B.Hit a b) : b ≠ B.zero := h.symm.left

theorem le_of_hits (h : ∀ z, B.Hit z a → B.Hit z b) : B.Le a b := by
  have e : B.inf a (B.compl b) = B.zero := by
    apply Classical.byContradiction
    intro t
    exact (h _ (Hit.symm (show B.Hit a (B.compl b) from t))).symm (B.inf_compl b)
  have f := B.inf_dist a b (B.compl b)
  rw [B.sup_compl,B.inf_one,e,B.sup_zero] at f
  exact f.symm

theorem Part.subcell {ι : Type} {x : ι → B.El} (p : B.Part x)
    (i : ι) (h : ∀ j, B.Hit a (x j) → i = j) : B.Le a (x i) := by
  apply le_of_hits
  intro z f
  obtain ⟨j,k⟩ := p.1 _ f
  rw [h j (k.symm.up (B.le_last ..) |>.symm)]
  exact (k.symm.up (B.le_first ..)).symm

theorem hit_sup : B.Hit a (B.sup b c) ↔ B.Hit a b ∨ B.Hit a c := by
  constructor
  · intro h
    by_cases u : B.inf a b = B.zero
    · right; intro v
      apply h
      rw [B.inf_dist,u,v,B.sup_zero]
    · exact Or.inl u
  · rintro (h|h)
    · exact h.up (B.absorb ..)
    · exact h.up (by rw [B.sup_comm]; exact B.absorb ..)

/-- A union over a finite list. Repeated indices are harmless. -/
def union {ι : Type} (B : BA.{u}) (l : List ι) (x : ι → B.El) :=
  l.foldr (fun i z => B.sup (x i) z) B.zero

theorem hit_union {ι : Type} (l : List ι) (x : ι → B.El) :
    B.Hit a (B.union l x) ↔ ∃ i ∈ l, B.Hit a (x i) := by
  induction l with
  | nil => exact ⟨fun h => False.elim (h.right rfl),by simp⟩
  | cons i l ih =>
    change B.Hit a (B.sup (x i) (B.union l x)) ↔ _
    rw [hit_sup,ih]
    constructor
    · rintro (h|⟨j,h,e⟩)
      · exact ⟨i,List.mem_cons_self,h⟩
      · exact ⟨j,List.mem_cons_of_mem _ h,e⟩
    · rintro ⟨j,h,e⟩
      rcases List.mem_cons.mp h with rfl|u
      · exact .inl e
      · exact .inr ⟨_,u,e⟩

/-- Unions are characterized by which elements have nonzero overlap. -/
theorem group {ι : Type} {x : ι → B.El} (l : List ι) (covers : ∀ i, i ∈ l)
    (p : ι → Prop) [DecidablePred p] :
    B.Hit a (B.union (l.filter p) x) ↔ ∃ i, p i ∧ B.Hit a (x i) := by
  rw [hit_union]
  simp [List.mem_filter,covers]

theorem Split.grouped {n : Nat} {p : List Nat} {x : Fin n → B.El}
    {y : Fin p.length → B.El} (part : B.Part x) (h : B.Split p x y) (i : Fin n) :
    x i = B.union ((List.finRange p.length).filter fun j => p.get j = i.val) y := by
  apply Le.antisymm <;> apply le_of_hits <;> intro z f
  · rw [hit_union]
    obtain ⟨j,g⟩ := h.1.1 _ f
    have parent := h.2 i j (g.symm.up (B.le_last ..) |>.symm)
    exact ⟨j,by simpa using parent,(g.symm.up (B.le_first ..)).symm⟩
  · obtain ⟨j,m,g⟩ := (hit_union ..).mp f
    have parent : p.get j = i.val := by simpa using m
    exact g.up (part.subcell _ (fun k r => Fin.ext (parent.symm.trans (h.2 k j r.symm))))

/-- The overlap formulation also follows from the usual grouped joins,
    so the two presentations agree on partitions. -/
theorem split_of_grouped {n : Nat} {p : List Nat} {x : Fin n → B.El}
    {y : Fin p.length → B.El} (old : B.Part x)
    (disjoint : ∀ i j, B.Hit (y i) (y j) → i = j)
    (eq : ∀ i, x i = B.union ((List.finRange p.length).filter fun j => p.get j = i.val) y) :
    B.Split p x y := by
  refine ⟨⟨?_,disjoint⟩,?_⟩
  · intro u ne
    obtain ⟨i,h⟩ := old.1 u ne
    rw [eq i] at h
    obtain ⟨j,_,g⟩ := (hit_union ..).mp h
    exact ⟨j,g⟩
  intro i j h
  have u := h.symm
  rw [eq i] at u
  obtain ⟨k,m,f⟩ := (hit_union ..).mp u
  rw [disjoint j k f]
  simpa using m

theorem top_part (B : BA.{u}) : B.Part (fun _ : Fin 1 => B.one) := by
  refine ⟨fun u ne => ⟨0,?_⟩, fun i j _ => Fin.ext (by omega)⟩
  change B.inf u B.one ≠ B.zero
  rwa [B.inf_one]

end BA

end FrontierResearch.Boolean
