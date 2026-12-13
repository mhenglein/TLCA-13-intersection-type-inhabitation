import FrontierResearch.Boolean.Complete

namespace FrontierResearch.Boolean
open Rules Ty Sys

/-- A finitary syntax for a fragment of first-order Boolean algebra.
    Inputs are cells partitioning 1, initially just [1]. In a split, quantify
    one part per entry of parents. Their joins grouped by parent must equal
    the input cells and the parts must be pairwise disjoint. Zero is allowed.
    For every such partition, the children must not all hold on it. -/
inductive Formula where
  | yes
  | split (parents : List Nat) (width : Nat) (children : Fin width → Formula)

namespace Formula

/-- Interpret on finite stages. Each split can take place at any later stage. -/
def Holds (L : Tower) {i : Nat} (c : L.Row i → Nat) : Formula → Prop
  | yes => True
  | split parents width children =>
    ∀ j (h : i ≤ j) (d : L.Row j → Nat),
      (∀ r, parents[d r]? = some (c (L.back h r))) →
      ¬ ∀ k : Fin width, Holds L (i := j) d (children k)

def Valid (q : Formula) := ∀ L : Tower, Holds L (i := 0) (fun _ => 0) q

end Formula

def entries (xs : List S) : List (Nat × Path) :=
  xs.zipIdx.flatMap (fun e => (paths e.1).map (fun p => (e.2,p)))

def width (es : List (Nat × Path)) :=
  es.foldr (fun e n => max e.2.length n) 0

def domains (es : List (Nat × Path)) (k : Nat) : List S :=
  es.map (fun e => slot e.2 k)

def translate : Nat → List S → Formula
  | 0, _ => .yes
  | n+1, xs =>
    let es := entries xs
    .split (es.map Prod.fst) (width es) (fun k => translate n (domains es k.val))

/-- No search over terms or models is performed by the compiler. -/
def sentence (A : S) : Formula := translate (rank A) [A]

variable {i n : Nat} {A : S} {xs : List S} {es : List (Nat × Path)} {p : Path}

theorem entry (e : xs[i]? = some A) : (i,p) ∈ entries xs ↔ p ∈ paths A := by
  constructor
  · intro h
    obtain ⟨⟨B,j⟩,m,t⟩ := List.mem_flatMap.mp h
    obtain ⟨q,g,v⟩ := List.mem_map.mp t
    change (j,q) = (i,p) at v
    cases v
    have r : xs[i]? = some B := List.mem_zipIdx_iff_getElem?.mp m
    cases Option.some.inj (r.symm.trans e)
    exact g
  · intro h
    exact List.mem_flatMap.mpr ⟨(A,i),List.mem_zipIdx_iff_getElem?.mpr e,
      List.mem_map.mpr ⟨p,h,rfl⟩⟩

theorem part {j : Nat} :
    (es.map Prod.fst)[j]? = some i ↔ ∃ p, es[j]? = some (i,p) := by
  rw [List.getElem?_map]
  cases es[j]? with
  | none => simp
  | some e => cases e; simp

theorem enough (h : (i,p) ∈ es) : p.length ≤ width es := by
  induction es with
  | nil => cases h
  | cons e es ih =>
    rcases List.mem_cons.mp h with rfl | m
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih m) (Nat.le_max_right ..)

theorem slots {j : Nat} (e : es[j]? = some (i,p)) (k : Nat) :
    (domains es k)[j]? = some (slot p k) := by
  rw [domains,List.getElem?_map,e]; rfl

theorem compiled {L : Tower} {C : L.Col i} {c : L.Row i → Nat}
    (labels : ∀ r, xs[c r]? = some (C r)) (n : Nat) :
    Formula.Holds L (i := i) c (translate n xs) ↔ L.test n C := by
  induction n generalizing i xs with
  | zero => rfl
  | succ n ih =>
    let es := entries xs
    constructor
    · intro ok j e p hp all
      obtain ⟨d,H⟩ := Classical.axiomOfChoice (fun r =>
        List.mem_iff_getElem?.mp ((entry (labels (L.back e r))).mpr (hp r)))
      apply ok j e d (fun r => part.mpr ⟨p r,H r⟩)
      intro k
      exact (ih (i := j) (C := fun r => slot (p r) k.val)
        (fun r => slots (H r) k.val)).mpr (all k.val)
    · intro ok j e d h all
      obtain ⟨p,H⟩ := Classical.axiomOfChoice (fun r =>
        show ∃ q, es[d r]? = some (c (L.back e r),q) from part.mp (h r))
      apply ok j e p (fun r => (entry (labels _)).mp
        (List.mem_iff_getElem?.mpr ⟨_,H r⟩))
      intro k
      by_cases hk : k < width es
      · exact (ih (i := j) (C := fun r => slot (p r) k)
          (fun r => slots (H r) k)).mp (all ⟨k,hk⟩)
      · have eq : (fun r => slot (p r) k) = (fun _ => T) := by
          funext r
          exact long_slot (Nat.le_trans (enough (List.mem_iff_getElem?.mpr ⟨_,H r⟩))
            (Nat.le_of_not_lt hk))
        rw [eq]
        exact (Tower.at_depth (fun _ => Nat.zero_le n)).mp (Tower.top_good L j)

theorem reduction (A : S) : Inhab A ↔ (sentence A).Valid := by
  rw [characterization]
  apply forall_congr'
  intro L
  exact (Tower.at_depth (L := L) (i := 0) (C := fun _ => A)
    (fun _ => Nat.le_refl (rank A))).trans
    (compiled (xs := [A]) (c := fun _ => 0) (fun _ => rfl) (rank A)).symm


end FrontierResearch.Boolean
