import FrontierResearch.Recognition.Raw
import FrontierResearch.Regular

namespace FrontierResearch.Recognition

/-! ## Finite certificates for ordered unfolding equality

`treeWitness` is an executable Boolean test.  Its input is an ordinary
`Computability.Tree`, so the existing exhaustive `sample` enumeration gives a
single natural-number stage for every possible finite certificate.  The proof
of completeness uses only a finite restriction of a bisimulation; the
Boolean checker itself contains no proposition-valued oracle.
-/

namespace RecursiveRegular

open Computability Tree
open Classical
open FrontierResearch.Recursive.Syntax
open FrontierResearch.Regular
open FrontierResearch.Recognition.Curry

abbrev Ty := FrontierResearch.Recursive.Syntax.Ty

/-! ### A tree encoding of lists of pairs of recursive types -/

def pairRead : Tree → Ty × Ty
  | .node left right => (Curry.read left, Curry.read right)
  | _ => (.atom 0, .atom 0)

def pairsRead : Tree → List (Ty × Ty)
  | .leaf => []
  | .node p rest => pairRead p :: pairsRead rest

def pairCode (A B : Ty) : Tree := .node (rawCode A) (rawCode B)

def pairsCode : List (Ty × Ty) → Tree
  | [] => .leaf
  | (A, B) :: ps => .node (pairCode A B) (pairsCode ps)

@[simp] theorem pairRead_code (A B : Ty) : pairRead (pairCode A B) = (A, B) := by
  simp [pairRead, pairCode]

@[simp] theorem pairsRead_code (ps : List (Ty × Ty)) : pairsRead (pairsCode ps) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨A, B⟩
    simp [pairsRead, pairRead, pairCode, pairsCode, ih]

theorem pairsRead_surjective (ps : List (Ty × Ty)) :
    ∃ t : Tree, pairsRead t = ps := ⟨pairsCode ps, pairsRead_code ps⟩

def pairEq (p q : Ty × Ty) : Bool := decide (p = q)

theorem pairEq_eq (p q : Ty × Ty) : pairEq p q = true ↔ p = q := by
  simp [pairEq]

def pairMem (ps : List (Ty × Ty)) (A B : Ty) : Bool :=
  ps.any (fun p => pairEq p (A, B))

theorem pairMem_iff (ps : List (Ty × Ty)) (A B : Ty) :
    pairMem ps A B = true ↔ (A, B) ∈ ps := by
  simp [pairMem, List.any_eq_true, pairEq_eq]

/-! ### The executable local bisimulation condition -/

def layerCheck (d : Table b) (ps : List (Ty × Ty)) (A B : Ty) : Bool :=
  match expose d A, expose d B with
  | .atom i, .atom j => decide (i = j)
  | .arr A₁ A₂, .arr B₁ B₂ =>
      pairMem ps A₁ B₁ && pairMem ps A₂ B₂
  | .meet A₁ A₂, .meet B₁ B₂ =>
      pairMem ps A₁ B₁ && pairMem ps A₂ B₂
  | _, _ => false

def treeWitness (d : Table b) (A B : Ty) (certificate : Tree) : Bool :=
  let ps := pairsRead certificate
  pairMem ps A B && ps.all (fun p => layerCheck d ps p.1 p.2)

def certRelation (ps : List (Ty × Ty)) (A B : Ty) : Prop := (A, B) ∈ ps

theorem layerCheck_sound {d : Table b} {ps : List (Ty × Ty)} {A B : Ty}
    (h : layerCheck d ps A B = true) :
    Layer (certRelation ps) (expose d A) (expose d B) := by
  cases ha : expose d A with
  | atom i =>
    cases hb : expose d B with
    | atom j =>
      simp [layerCheck, ha, hb] at h
      have hij : i = j := by simpa using h
      subst j
      exact .leaf i
    | arr B₁ B₂ | meet B₁ B₂ => simp [layerCheck, ha, hb] at h
  | arr A₁ A₂ =>
    cases hb : expose d B with
    | atom j => simp [layerCheck, ha, hb] at h
    | arr B₁ B₂ =>
      simp only [layerCheck, ha, hb] at h
      simp only [Bool.and_eq_true] at h
      exact .arr ((pairMem_iff ps _ _).mp h.1) ((pairMem_iff ps _ _).mp h.2)
    | meet B₁ B₂ => simp [layerCheck, ha, hb] at h
  | meet A₁ A₂ =>
    cases hb : expose d B with
    | atom j => simp [layerCheck, ha, hb] at h
    | arr B₁ B₂ => simp [layerCheck, ha, hb] at h
    | meet B₁ B₂ =>
      simp only [layerCheck, ha, hb] at h
      simp only [Bool.and_eq_true] at h
      exact .meet ((pairMem_iff ps _ _).mp h.1) ((pairMem_iff ps _ _).mp h.2)

theorem treeWitness_sound {d : Table b} {A B : Ty} {certificate : Tree}
    (h : treeWitness d A B certificate = true) : TreeEq d A B := by
  let ps := pairsRead certificate
  have h' : pairMem ps A B = true ∧
      ps.all (fun p => layerCheck d ps p.1 p.2) = true := by
    simpa [treeWitness, ps] using h
  refine ⟨certRelation ps, ?_, (pairMem_iff ps A B).mp h'.1⟩
  intro X Y hXY
  exact layerCheck_sound (List.all_eq_true.mp h'.2 (X, Y) hXY)

/-! ### A finite subexpression universe -/

def subterms : Ty → List Ty
  | .atom i => [.atom i]
  | .arr A B => .arr A B :: (subterms A ++ subterms B)
  | .meet A B => .meet A B :: (subterms A ++ subterms B)

def bodyList (d : Table b) : List Ty := (List.range b).map d.body

def nodes (d : Table b) (A B : Ty) : List Ty :=
  subterms A ++ (subterms B ++ List.flatMap subterms (bodyList d))

theorem subterms_self (A : Ty) : A ∈ subterms A := by
  cases A <;> simp [subterms]

theorem subterms_left_arr (A B : Ty) : A ∈ subterms (.arr A B) := by
  simp [subterms, subterms_self]

theorem subterms_right_arr (A B : Ty) : B ∈ subterms (.arr A B) := by
  simp [subterms, subterms_self]

theorem subterms_left_meet (A B : Ty) : A ∈ subterms (.meet A B) := by
  simp [subterms, subterms_self]

theorem subterms_right_meet (A B : Ty) : B ∈ subterms (.meet A B) := by
  simp [subterms, subterms_self]

theorem subterms_closed {Z X Y : Ty} (hX : X ∈ subterms Z) (hY : Y ∈ subterms X) :
    Y ∈ subterms Z := by
  induction Z generalizing X Y with
  | atom i =>
    simp [subterms] at hX
    subst X
    exact hY
  | arr A B ihA ihB =>
    simp only [subterms, List.mem_cons, List.mem_append] at hX ⊢
    rcases hX with rfl | hX | hX
    · simpa [subterms, List.mem_cons, List.mem_append] using hY
    · exact Or.inr (Or.inl (ihA hX hY))
    · exact Or.inr (Or.inr (ihB hX hY))
  | meet A B ihA ihB =>
    simp only [subterms, List.mem_cons, List.mem_append] at hX ⊢
    rcases hX with rfl | hX | hX
    · simpa [subterms, List.mem_cons, List.mem_append] using hY
    · exact Or.inr (Or.inl (ihA hX hY))
    · exact Or.inr (Or.inr (ihB hX hY))

theorem body_mem_nodes {d : Table b} {i : Nat} (hi : i < b) (A B : Ty) :
    d.body i ∈ nodes d A B := by
  apply List.mem_append.mpr
  right
  apply List.mem_append.mpr
  right
  apply (List.mem_flatMap).mpr
  refine ⟨d.body i, ?_, subterms_self _⟩
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

theorem nodes_closed {d : Table b} {A B X Y : Ty}
    (hX : X ∈ nodes d A B) (hY : Y ∈ subterms X) : Y ∈ nodes d A B := by
  unfold nodes at hX ⊢
  rcases List.mem_append.mp hX with hX | hX
  · exact List.mem_append.mpr (Or.inl (subterms_closed hX hY))
  · rcases List.mem_append.mp hX with hX | hX
    · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (subterms_closed hX hY))))
    · rcases (List.mem_flatMap.mp hX) with ⟨Z, hZ, hXZ⟩
      exact List.mem_append.mpr (Or.inr (List.mem_append.mpr
        (Or.inr (List.mem_flatMap.mpr ⟨Z, hZ, subterms_closed hXZ hY⟩))))

theorem expose_mem_nodes {d : Table b} {A B X : Ty}
    (hX : X ∈ nodes d A B) : expose d X ∈ nodes d A B := by
  cases X with
  | atom i =>
    by_cases hi : i < b
    · simpa [expose, hi] using body_mem_nodes hi A B
    · simpa [expose, hi] using hX
  | arr X Y =>
    simpa [expose] using hX
  | meet X Y =>
    simpa [expose] using hX

theorem expose_subterm_mem_nodes {d : Table b} {A B X Y : Ty}
    (hX : X ∈ nodes d A B) (hY : Y ∈ subterms (expose d X)) :
    Y ∈ nodes d A B := nodes_closed (expose_mem_nodes hX) hY

/-! ### Restricting a bisimulation to the finite universe -/

def nodePairs (xs : List Ty) : List (Ty × Ty) :=
  List.flatMap (fun X => xs.map (fun Y => (X, Y))) xs

noncomputable def restrictPairs (R : Ty → Ty → Prop) (xs : List Ty) : List (Ty × Ty) :=
  (nodePairs xs).filter (fun p => if R p.1 p.2 then true else false)

theorem restrictPairs_mem {R : Ty → Ty → Prop} {xs : List Ty} {X Y : Ty}
    (hX : X ∈ xs) (hY : Y ∈ xs) (hR : R X Y) :
    (X, Y) ∈ restrictPairs R xs := by
  classical
  apply List.mem_filter.mpr
  refine ⟨?_, ?_⟩
  · apply List.mem_flatMap.mpr
    exact ⟨X, hX, List.mem_map.mpr ⟨Y, hY, rfl⟩⟩
  · simp [hR]

theorem restrictPairs_layer {d : Table b} {A B : Ty} {R : Ty → Ty → Prop}
    (hbis : Bisim d R) :
    ∀ X Y, (X, Y) ∈ restrictPairs R (nodes d A B) →
      layerCheck d (restrictPairs R (nodes d A B)) X Y = true := by
  classical
  intro X Y hXY
  let ns := nodes d A B
  let ps := restrictPairs R ns
  have hfilter : (X, Y) ∈ nodePairs ns ∧ (if R X Y then true else false) = true :=
    (List.mem_filter.mp hXY)
  have hR : R X Y := by
    by_cases h : R X Y
    · exact h
    · simp [h] at hfilter
  have hlayer := hbis X Y hR
  have hX : X ∈ ns := by
    rcases List.mem_flatMap.mp hfilter.1 with ⟨Z, hZ, hpair⟩
    rcases List.mem_map.mp hpair with ⟨W, hW, hEq⟩
    cases hEq
    exact hZ
  have hY : Y ∈ ns := by
    rcases List.mem_flatMap.mp hfilter.1 with ⟨Z, hZ, hpair⟩
    rcases List.mem_map.mp hpair with ⟨W, hW, hEq⟩
    cases hEq
    exact hW
  generalize hx : expose d X = X' at hlayer
  generalize hy : expose d Y = Y' at hlayer
  cases hlayer with
  | leaf i => simp [layerCheck, hx, hy]
  | @arr A₁ B₁ A₂ B₂ h₁ h₂ =>
    have h₁L : A₁ ∈ nodes d A B :=
      expose_subterm_mem_nodes (Y := A₁) hX (by simpa [hx] using subterms_left_arr A₁ A₂)
    have h₁R : B₁ ∈ nodes d A B :=
      expose_subterm_mem_nodes (Y := B₁) hY (by simpa [hy] using subterms_left_arr B₁ B₂)
    have h₂L : A₂ ∈ nodes d A B :=
      expose_subterm_mem_nodes (Y := A₂) hX (by simpa [hx] using subterms_right_arr A₁ A₂)
    have h₂R : B₂ ∈ nodes d A B :=
      expose_subterm_mem_nodes (Y := B₂) hY (by simpa [hy] using subterms_right_arr B₁ B₂)
    have c₁ := restrictPairs_mem h₁L h₁R h₁
    have c₂ := restrictPairs_mem h₂L h₂R h₂
    exact by
      simp [layerCheck, hx, hy, pairMem_iff, c₁, c₂]
  | @meet A₁ B₁ A₂ B₂ h₁ h₂ =>
    have h₁L : A₁ ∈ nodes d A B :=
      expose_subterm_mem_nodes (Y := A₁) hX (by simpa [hx] using subterms_left_meet A₁ A₂)
    have h₁R : B₁ ∈ nodes d A B :=
      expose_subterm_mem_nodes (Y := B₁) hY (by simpa [hy] using subterms_left_meet B₁ B₂)
    have h₂L : A₂ ∈ nodes d A B :=
      expose_subterm_mem_nodes (Y := A₂) hX (by simpa [hx] using subterms_right_meet A₁ A₂)
    have h₂R : B₂ ∈ nodes d A B :=
      expose_subterm_mem_nodes (Y := B₂) hY (by simpa [hy] using subterms_right_meet B₁ B₂)
    have c₁ := restrictPairs_mem h₁L h₁R h₁
    have c₂ := restrictPairs_mem h₂L h₂R h₂
    exact by
      simp [layerCheck, hx, hy, pairMem_iff, c₁, c₂]

theorem treeWitness_complete {d : Table b} {A B : Ty} (h : TreeEq d A B) :
    ∃ certificate : Tree, treeWitness d A B certificate = true := by
  classical
  obtain ⟨R, hbis, hroot⟩ := h
  let ns := nodes d A B
  let ps := restrictPairs R ns
  have hA : A ∈ ns := by
    exact List.mem_append.mpr (Or.inl (subterms_self A))
  have hB : B ∈ ns := by
    exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (subterms_self B))))
  have hroot' : (A, B) ∈ ps := restrictPairs_mem hA hB hroot
  have hall : ∀ X Y, (X, Y) ∈ ps → layerCheck d ps X Y = true := by
    intro X Y hXY
    exact restrictPairs_layer hbis X Y hXY
  obtain ⟨certificate, hcode⟩ := pairsRead_surjective ps
  refine ⟨certificate, ?_⟩
  rw [treeWitness, hcode]
  rw [Bool.and_eq_true]
  constructor
  · exact pairMem_iff ps A B |>.mpr hroot'
  · exact List.all_eq_true.mpr (fun p hp => hall p.1 p.2 hp)

theorem treeWitness_iff {d : Table b} {A B : Ty} :
    TreeEq d A B ↔ ∃ certificate : Tree, treeWitness d A B certificate = true := by
  constructor
  · exact treeWitness_complete
  · rintro ⟨certificate, h⟩
    exact treeWitness_sound h

def treeStage (d : Table b) (A B : Ty) (n : Nat) : Bool :=
  treeWitness d A B (Recognition.sample n)

theorem treeStage_iff {d : Table b} {A B : Ty} :
    TreeEq d A B ↔ ∃ n, treeStage d A B n = true := by
  rw [treeWitness_iff]
  constructor
  · rintro ⟨certificate, h⟩
    obtain ⟨n, hn⟩ := Recognition.sample_surj certificate
    exact ⟨n, by simpa [treeStage, hn] using h⟩
  · rintro ⟨n, h⟩
    exact ⟨Recognition.sample n, by simpa [treeStage] using h⟩

/-! Two controls for the finite-certificate interface. -/

theorem positive_control :
    ∃ n, treeStage Regular.twins (.atom 0) (.atom 1) n = true := by
  apply treeStage_iff.mp
  exact Regular.twins_equal

theorem negative_control :
    ∀ n, treeStage Regular.twins
      (.arr (.atom 0) (.atom 2)) (.arr (.atom 1) (.atom 3)) n = false := by
  intro n
  cases h : treeStage Regular.twins
      (.arr (.atom 0) (.atom 2)) (.arr (.atom 1) (.atom 3)) n with
  | false => rfl
  | true =>
    exfalso
    apply Regular.mixed_different
    exact treeWitness_sound (by simpa [treeStage, h])

end RecursiveRegular
end FrontierResearch.Recognition
