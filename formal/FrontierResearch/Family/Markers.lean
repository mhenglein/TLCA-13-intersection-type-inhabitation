import FrontierResearch.Family.Sets

noncomputable section

local instance propDecidable (p : Prop) : Decidable p := Classical.propDecidable p

namespace FrontierResearch.Family

inductive Marker where
  | zero
  | one
  | two
  | three

def Index (V : Type) := Marker ⊕ (V ⊕ V)

def marker {V : Type} (X : Index V → Prop) (m : Marker) : Prop :=
  X (.inl m)

def left {V : Type} (v : V) : Index V := .inr (.inl v)

def right {V : Type} (v : V) : Index V := .inr (.inr v)

def leftSet {V : Type} : Index V → Prop
  | .inl _ => False
  | .inr (.inl _) => True
  | .inr (.inr _) => False

def rightSet {V : Type} : Index V → Prop
  | .inl _ => False
  | .inr (.inl _) => False
  | .inr (.inr _) => True

def markerPair {V : Type} (a b : Marker) : Index V → Prop
  | .inl m => m = a ∨ m = b
  | .inr _ => False

def vertexPair {V : Type} (v : V) : Index V → Prop
  | .inl _ => False
  | .inr (.inl u) => u = v
  | .inr (.inr u) => u = v

def flip {V : Type} (X : Index V → Prop) : Index V → Prop := fun i => ¬ X i

def emptyVertices {V : Type} (X : Index V → Prop) : Prop :=
  ∀ v, ¬ X (left v) ∧ ¬ X (right v)

def pairSubset {V : Type} (X : Index V → Prop) (a b : V) : Prop :=
  (∀ v, X (left v) → v = a) ∧ (∀ v, X (right v) → v = b)

def matched {V : Type} (X : Index V → Prop) : Prop :=
  ∃ v, pairSubset X v v

def edgePair {V : Type} (R : V → V → Prop) (X : Index V → Prop) : Prop :=
  ∃ a b, R a b ∧ pairSubset X a b

def atMostOne {V : Type} (X : Index V → Prop) : Prop :=
  ¬ (marker X .one ∧ marker X .two) ∧
    ¬ (marker X .one ∧ marker X .three) ∧
    ¬ (marker X .two ∧ marker X .three)

def Good {V : Type} (R : V → V → Prop) (X : Index V → Prop) : Prop :=
  atMostOne X ∧
    (marker X .one → emptyVertices X) ∧
    (marker X .two → matched X) ∧
    (marker X .three → edgePair R X)

def F {V : Type} (R : V → V → Prop) (X : Index V → Prop) : Prop :=
  if marker X .zero then Good R X else ¬ Good R (flip X)

theorem flip_flip {V : Type} (X : Index V → Prop) : flip (flip X) = X := by
  classical
  funext i
  simp [flip]

theorem empty_down {V : Type} {X Y : Index V → Prop}
    (hXY : ∀ i, X i → Y i) (hY : emptyVertices Y) : emptyVertices X := by
  intro v
  exact ⟨fun hx => (hY v).1 (hXY _ hx), fun hx => (hY v).2 (hXY _ hx)⟩

theorem pair_down {V : Type} {X Y : Index V → Prop} {a b : V}
    (hXY : ∀ i, X i → Y i) (hY : pairSubset Y a b) : pairSubset X a b := by
  exact ⟨fun v hx => hY.1 v (hXY _ hx), fun v hx => hY.2 v (hXY _ hx)⟩

theorem matched_down {V : Type} {X Y : Index V → Prop}
    (hXY : ∀ i, X i → Y i) (hY : matched Y) : matched X := by
  obtain ⟨v, hv⟩ := hY
  exact ⟨v, pair_down hXY hv⟩

theorem edgePair_down {V : Type} {R : V → V → Prop} {X Y : Index V → Prop}
    (hXY : ∀ i, X i → Y i) (hY : edgePair R Y) : edgePair R X := by
  obtain ⟨a, b, hab, hp⟩ := hY
  exact ⟨a, b, hab, pair_down hXY hp⟩

theorem atMostOne_down {V : Type} {X Y : Index V → Prop}
    (hXY : ∀ i, X i → Y i) (hY : atMostOne Y) : atMostOne X := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact hY.1 ⟨hXY _ h.1, hXY _ h.2⟩
  · intro h
    exact hY.2.1 ⟨hXY _ h.1, hXY _ h.2⟩
  · intro h
    exact hY.2.2 ⟨hXY _ h.1, hXY _ h.2⟩

theorem Good_down {V : Type} {R : V → V → Prop} {X Y : Index V → Prop}
    (hXY : ∀ i, X i → Y i) (hY : Good R Y) : Good R X := by
  refine ⟨atMostOne_down hXY hY.1, ?_, ?_, ?_⟩
  · intro hx
    exact empty_down hXY (hY.2.1 (hXY _ hx))
  · intro hx
    exact matched_down hXY (hY.2.2.1 (hXY _ hx))
  · intro hx
    exact edgePair_down hXY (hY.2.2.2 (hXY _ hx))

theorem not_atMostOne_flip {V : Type} {X : Index V → Prop}
    (hX : atMostOne X) : ¬ atMostOne (flip X) := by
  by_cases h1 : marker X .one <;>
  by_cases h2 : marker X .two <;>
  by_cases h3 : marker X .three <;>
  simp_all [atMostOne, marker, flip, h1, h2, h3]

theorem F_pair01 {V : Type} {R : V → V → Prop} {X : Index V → Prop}
    (h0 : marker X .zero) (h1 : marker X .one)
    (h2 : ¬ marker X .two) (h3 : ¬ marker X .three) :
    F R X ↔ emptyVertices X := by
  unfold F
  rw [if_pos h0]
  simp [Good, atMostOne, h1, h2, h3]

theorem F_pair02 {V : Type} {R : V → V → Prop} {X : Index V → Prop}
    (h0 : marker X .zero) (h1 : ¬ marker X .one)
    (h2 : marker X .two) (h3 : ¬ marker X .three) :
    F R X ↔ matched X := by
  unfold F
  rw [if_pos h0]
  simp [Good, atMostOne, h1, h2, h3]

theorem F_pair03 {V : Type} {R : V → V → Prop} {X : Index V → Prop}
    (h0 : marker X .zero) (h1 : ¬ marker X .one)
    (h2 : ¬ marker X .two) (h3 : marker X .three) :
    F R X ↔ edgePair R X := by
  unfold F
  rw [if_pos h0]
  simp [Good, atMostOne, h1, h2, h3]

theorem F_dual {V : Type} (R : V → V → Prop) (X : Index V → Prop) :
    F R (flip X) ↔ ¬ F R X := by
  classical
  unfold F
  by_cases h0 : marker X .zero
  · have hc0 : ¬ marker (flip X) .zero := by
      intro hc
      exact hc h0
    rw [if_neg hc0, if_pos h0, flip_flip]
  · have hc0 : marker (flip X) .zero := by
      change ¬ marker X .zero
      exact h0
    rw [if_pos hc0, if_neg h0]
    simp

theorem F_down {V : Type} {R : V → V → Prop} {X Y : Index V → Prop}
    (hXY : ∀ i, X i → Y i) (hY : F R Y) : F R X := by
  classical
  have h0xy : marker X .zero → marker Y .zero := by
    intro hx
    exact hXY _ hx
  by_cases hy0 : marker Y .zero
  · have hYgood : Good R Y := by
      unfold F at hY
      rw [if_pos hy0] at hY
      exact hY
    by_cases hx0 : marker X .zero
    · unfold F
      rw [if_pos hx0]
      exact Good_down hXY hYgood
    · unfold F
      rw [if_neg hx0]
      intro hflip
      exact not_atMostOne_flip (atMostOne_down hXY hYgood.1) hflip.1
  · have hx0 : ¬ marker X .zero := by
      intro hx
      exact hy0 (h0xy hx)
    have hflip : ∀ i, flip Y i → flip X i := by
      intro i hi hxi
      exact hi (hXY i hxi)
    unfold F at hY ⊢
    rw [if_neg hy0] at hY
    rw [if_neg hx0]
    intro hgood
    exact hY (Good_down hflip hgood)

def graphGame {V : Type} (R : V → V → Prop) : Game (Index V) where
  ok := F R
  down := fun hXY hY => F_down hXY hY
  dual := fun X => F_dual R X

def graphParams {V : Type} : Params (Index V → Prop) where
  L := leftSet
  R := rightSet
  E := markerPair .zero .one
  Dg := markerPair .zero .two
  H := markerPair .zero .three

def inputE {V : Type} (x : Index V → Prop) : Index V → Prop :=
  fun i => markerPair .zero .one i ∨ (x i ∧ leftSet i)

def inputR {V : Type} (x : Index V → Prop) : Index V → Prop :=
  fun i => markerPair .zero .one i ∨ (x i ∧ rightSet i)

def inputD {V : Type} (x : Index V → Prop) : Index V → Prop :=
  fun i => markerPair .zero .two i ∨ (x i ∧ (leftSet i ∨ rightSet i))

def inputH {V : Type} (x y : Index V → Prop) : Index V → Prop :=
  fun i => markerPair .zero .three i ∨
    ((x i ∧ leftSet i) ∨ (y i ∧ rightSet i))

theorem graph_point_iff {V : Type} (R : V → V → Prop) (x : Index V → Prop) :
    point (graphGame R).ops graphParams x ↔
      (¬ F R (inputE x) ∧ ¬ F R (inputR x) ∧ F R (inputD x)) := by
  rfl

theorem graph_edge_iff {V : Type} (R : V → V → Prop)
    (x y : Index V → Prop) :
    edge (graphGame R).ops graphParams x y ↔ F R (inputH x y) := by
  rfl

theorem inputE_markers {V : Type} (x : Index V → Prop) :
    marker (inputE x) .zero ∧ marker (inputE x) .one ∧
      ¬ marker (inputE x) .two ∧ ¬ marker (inputE x) .three := by
  simp [inputE, marker, markerPair, leftSet]

theorem inputR_markers {V : Type} (x : Index V → Prop) :
    marker (inputR x) .zero ∧ marker (inputR x) .one ∧
      ¬ marker (inputR x) .two ∧ ¬ marker (inputR x) .three := by
  simp [inputR, marker, markerPair, rightSet]

theorem inputD_markers {V : Type} (x : Index V → Prop) :
    marker (inputD x) .zero ∧ ¬ marker (inputD x) .one ∧
      marker (inputD x) .two ∧ ¬ marker (inputD x) .three := by
  simp [inputD, marker, markerPair, leftSet, rightSet]

theorem inputH_markers {V : Type} (x y : Index V → Prop) :
    marker (inputH x y) .zero ∧ ¬ marker (inputH x y) .one ∧
      ¬ marker (inputH x y) .two ∧ marker (inputH x y) .three := by
  simp [inputH, marker, markerPair, leftSet, rightSet]

theorem point_parts {V : Type} {R : V → V → Prop} {x : Index V → Prop}
    (hx : point (graphGame R).ops graphParams x) :
    ∃ v, pairSubset x v v ∧
      (∃ u, x (left u)) ∧ (∃ u, x (right u)) := by
  rw [graph_point_iff] at hx
  obtain ⟨hxE, hxR, hxD⟩ := hx
  have hmE := inputE_markers x
  have hmR := inputR_markers x
  have hmD := inputD_markers x
  have hE : ¬ emptyVertices (inputE x) := by
    intro he
    exact hxE ((F_pair01 hmE.1 hmE.2.1 hmE.2.2.1 hmE.2.2.2).mpr he)
  have hR : ¬ emptyVertices (inputR x) := by
    intro he
    exact hxR ((F_pair01 hmR.1 hmR.2.1 hmR.2.2.1 hmR.2.2.2).mpr he)
  have hleft : ∃ u, x (left u) := by
    apply Classical.byContradiction
    intro hn
    apply hE
    intro u
    refine ⟨?_, ?_⟩
    · intro hs
      apply hn
      refine ⟨u, ?_⟩
      simpa [inputE, left, markerPair, leftSet] using hs
    · intro hs
      simpa [inputE, right, markerPair, leftSet] using hs
  have hright : ∃ u, x (right u) := by
    apply Classical.byContradiction
    intro hn
    apply hR
    intro u
    refine ⟨?_, ?_⟩
    · intro hs
      simpa [inputR, left, markerPair, rightSet] using hs
    · intro hs
      apply hn
      refine ⟨u, ?_⟩
      simpa [inputR, right, markerPair, rightSet] using hs
  obtain ⟨v, hv⟩ :=
    (F_pair02 hmD.1 hmD.2.1 hmD.2.2.1 hmD.2.2.2).mp hxD
  refine ⟨v, ?_, ?_⟩
  refine ⟨?_, ?_⟩
  · intro u hu
    apply hv.1 u
    simpa [inputD, left, markerPair, leftSet, rightSet] using hu
  · intro u hu
    apply hv.2 u
    simpa [inputD, right, markerPair, leftSet, rightSet] using hu
  · exact ⟨hleft, hright⟩

theorem inputH_edge_iff {V : Type} {R : V → V → Prop}
    {x y : Index V → Prop} {a b : V}
    (hx : pairSubset x a a) (hy : pairSubset y b b)
    (hxl : ∃ u, x (left u)) (hyr : ∃ u, y (right u)) :
    F R (inputH x y) ↔ R a b := by
  have hm := inputH_markers x y
  rw [F_pair03 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2]
  constructor
  · intro he
    obtain ⟨u, v, huv, hp⟩ := he
    obtain ⟨ux, hux⟩ := hxl
    obtain ⟨vy, hvy⟩ := hyr
    have hux' : x (Sum.inr (.inl ux)) := by simpa [left] using hux
    have hvy' : y (Sum.inr (.inr vy)) := by simpa [right] using hvy
    have hsx : inputH x y (left ux) := by
      simp [inputH, left, markerPair, leftSet, rightSet, hux']
    have hsy : inputH x y (right vy) := by
      simp [inputH, right, markerPair, leftSet, rightSet, hvy']
    have hua : u = a := (hp.1 ux hsx).symm.trans (hx.1 ux hux)
    have hvb : v = b := (hp.2 vy hsy).symm.trans (hy.2 vy hvy)
    simpa [hua, hvb] using huv
  · intro hab
    refine ⟨a, b, hab, ?_⟩
    refine ⟨?_, ?_⟩
    · intro u hu
      have hxu : x (left u) := by
        simpa [inputH, left, markerPair, leftSet, rightSet] using hu
      exact hx.1 u hxu
    · intro v hv
      have hyv : y (right v) := by
        simpa [inputH, right, markerPair, leftSet, rightSet] using hv
      exact hy.2 v hyv

theorem realize {V : Type} (R : V → V → Prop) (_h : Nonempty V) :
    ∃ (I : Type) (g : Game I) (p : Params (I → Prop)), Represents R g p := by
  let g : Game (Index V) := graphGame R
  let p : Params (Index V → Prop) := graphParams
  let f : {x // point g.ops p x} → V := fun x =>
    Classical.choose (point_parts (R := R) x.property)
  have f_spec (x : {x // point g.ops p x}) :
      pairSubset x.val (f x) (f x) ∧
        (∃ u, x.val (left u)) ∧ (∃ u, x.val (right u)) := by
    exact Classical.choose_spec (point_parts (R := R) x.property)
  refine ⟨Index V, g, p, ?_⟩
  refine ⟨f, ?_, ?_⟩
  · intro v
    let q : Index V → Prop := vertexPair v
    have hq : point g.ops p q := by
      rw [show g = graphGame R by rfl, show p = graphParams by rfl,
        graph_point_iff]
      have hmE := inputE_markers q
      have hmR := inputR_markers q
      have hmD := inputD_markers q
      refine ⟨?_, ?_, ?_⟩
      · intro hf
        have he := (F_pair01 hmE.1 hmE.2.1 hmE.2.2.1 hmE.2.2.2).mp hf
        exact (he v).1 (by simp [q, inputE, vertexPair, left, markerPair, leftSet])
      · intro hf
        have he := (F_pair01 hmR.1 hmR.2.1 hmR.2.2.1 hmR.2.2.2).mp hf
        exact (he v).2 (by simp [q, inputR, vertexPair, right, markerPair, rightSet])
      · apply (F_pair02 hmD.1 hmD.2.1 hmD.2.2.1 hmD.2.2.2).mpr
        refine ⟨v, ?_⟩
        constructor
        · intro u hu
          have hq' : q (left u) := by
            simpa [q, inputD, vertexPair, left, markerPair, leftSet, rightSet] using hu
          simpa [q, vertexPair, left] using hq'
        · intro u hu
          have hq' : q (right u) := by
            simpa [q, inputD, vertexPair, right, markerPair, leftSet, rightSet] using hu
          simpa [q, vertexPair, right] using hq'
    let z : {x // point g.ops p x} := ⟨q, hq⟩
    refine ⟨z, ?_⟩
    have hz := f_spec z
    have hqv : q (left v) := by simp [q, vertexPair, left]
    exact (hz.1.1 v (by simpa [q] using hqv)).symm
  · intro x y
    simpa [g, p] using
      ((graph_edge_iff R x.val y.val).trans
        (inputH_edge_iff (f_spec x).1 (f_spec y).1
          (f_spec x).2.1 (f_spec y).2.2))

end FrontierResearch.Family

end
