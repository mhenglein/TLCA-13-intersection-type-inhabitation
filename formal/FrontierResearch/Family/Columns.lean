import FrontierResearch.Family.Paths

namespace FrontierResearch.Family
open Rules Ty

abbrev Row := Nat → Bool

/-- The freshness proof only needs invariance under single-bit changes. -/
def setBit (r : Row) (j : Nat) (b : Bool) : Row := fun i => if i = j then b else r i

def Small {D : Type} (f : Row → D) :=
  ∃ n : Nat, ∀ j ≥ n, ∀ r b, f (setBit r j b) = f r

theorem small_const {D : Type} (d : D) : Small (fun _ => d) :=
  ⟨0,fun _ _ _ _ => rfl⟩

theorem combine {D E F : Type} (op : D → E → F) {f : Row → D} {g : Row → E}
    (a : Small f) (b : Small g) : Small (fun r => op (f r) (g r)) := by
  obtain ⟨i,p⟩ := a
  obtain ⟨k,q⟩ := b
  refine ⟨max i k,?_⟩
  intro j h r bit
  have t := Nat.max_le.mp h
  exact congr (congrArg op (p j t.1 r bit)) (q j t.2 r bit)

inductive Mask where
  | bit (b : Bool)
  | var (i : Nat)
  | cap (a b : Mask)
  | cup (a b : Mask)

def Mask.run : Mask → Row → Bool
  | .bit b, _ => b
  | .var i, r => r i
  | .cap a b, r => a.run r && b.run r
  | .cup a b, r => a.run r || b.run r

inductive Cell where
  | atom (x : Mask)
  | gate (a b c d : Cell)

variable {s : Sys}
abbrev Column (s : Sys) := Row → Ty s

/-- The first pair corresponds to true and the second to false. -/
def Cell.run (z : Kit s) : Cell → Column s
  | .atom x, r => if x.run r then w else phi z.p
  | .gate a b c d, r => meet (arr (a.run z r) (arr (b.run z r) w))
      (arr (c.run z r) (arr (d.run z r) w))

/-- Reindexing the cells lets the same sweep handle different choices
    of atomic tests. It suffices that every new coordinate is small. -/
structure Axes where
  read : Row → Row
  finite : ∀ i, Small (fun r => read r i)

def direct : Axes where
  read := id
  finite i := ⟨i+1,fun _ h _ _ => if_neg (Nat.ne_of_lt h)⟩

namespace Axes
variable (axes : Axes)

theorem mask (x : Mask) : Small (x.run ∘ axes.read) := by
  induction x with
  | var i => exact axes.finite i
  | bit b => exact small_const b
  | cap _ _ a b => exact combine (fun i j => i && j) a b
  | cup _ _ a b => exact combine (fun i j => i || j) a b

theorem small (z : Kit s) (a : Cell) : Small (a.run z ∘ axes.read) := by
  induction a with
  | atom x => exact combine (fun b (_ : Unit) => if b then w else phi z.p) (axes.mask x) (small_const ())
  | gate _ _ _ _ a b c d =>
    exact combine meet (combine (fun j k => arr j (arr k w)) a b)
      (combine (fun j k => arr j (arr k w)) c d)

end Axes

theorem Mask.small (x : Mask) : Small x.run := direct.mask x

theorem Cell.small (z : Kit s) (a : Cell) : Small (a.run z) := direct.small z a

def pick (x : Mask) (a b : Column s) : Column s := fun r => if x.run r then a r else b r

theorem pick_small (x : Mask) {a b : Column s} (f : Small a) (g : Small b) :
    Small (pick x a b) :=
  combine (fun j t => if j then t.1 else t.2) x.small (combine Prod.mk f g)

/- Finite, cumulative lists. We never need to decide equality of functions. -/
private def pairs {D : Type} (f : D → D → D) (l : List D) :=
  l.flatMap fun a => l.map (f a)

private theorem in_pairs {D : Type} (f : D → D → D) {l : List D} {a b : D}
    (x : a ∈ l) (y : b ∈ l) : f a b ∈ pairs f l :=
  List.mem_flatMap.mpr ⟨a,x,List.mem_map.mpr ⟨b,y,rfl⟩⟩

def masks : Nat → List Mask
  | 0 => [.bit true, .bit false]
  | n+1 => masks n ++ (.var n :: (pairs .cap (masks n) ++ pairs .cup (masks n)))

theorem masksUp {x : Mask} {i j} (h : x ∈ masks i) (e : i ≤ j) : x ∈ masks j := by
  induction e with
  | refl => exact h
  | step _ ih => exact List.mem_append_left _ ih

theorem enumeratesMask (x : Mask) : ∃ n, x ∈ masks n := by
  induction x with
  | bit b => cases b <;> exact ⟨0,by simp [masks]⟩
  | var i => exact ⟨i+1,List.mem_append_right _ (List.mem_cons_self)⟩
  | cap a b p q | cup a b p q =>
    obtain ⟨i,f⟩ := p
    obtain ⟨j,g⟩ := q
    have u := masksUp f (Nat.le_max_left i j)
    have v := masksUp g (Nat.le_max_right i j)
    refine ⟨max i j + 1,List.mem_append_right _ (List.mem_cons_of_mem _ ?_)⟩
    first
    | exact List.mem_append_left _ (in_pairs Mask.cap u v)
    | exact List.mem_append_right _ (in_pairs Mask.cup u v)

def batch : Nat → List Cell
  | 0 => []
  | n+1 =>
    let l := batch n
    l ++ ((masks n).map Cell.atom ++ (l.flatMap fun a => l.flatMap fun b =>
      l.flatMap fun c => l.map (Cell.gate a b c)))

theorem batchUp {a : Cell} {i j} (h : a ∈ batch i) (e : i ≤ j) : a ∈ batch j := by
  induction e with
  | refl => exact h
  | step _ ih => exact List.mem_append_left _ ih

theorem enumerates (a : Cell) : ∃ n, a ∈ batch n := by
  induction a with
  | atom x =>
    obtain ⟨i,h⟩ := enumeratesMask x
    exact ⟨i+1,List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨x,h,rfl⟩))⟩
  | gate a b c d f g h k =>
    obtain ⟨i,u⟩ := f
    obtain ⟨j,v⟩ := g
    obtain ⟨l,w⟩ := h
    obtain ⟨m,y⟩ := k
    let n := max (max i j) (max l m)
    have a' := batchUp u (show i ≤ n by unfold n; omega)
    have b' := batchUp v (show j ≤ n by unfold n; omega)
    have c' := batchUp w (show l ≤ n by unfold n; omega)
    have d' := batchUp y (show m ≤ n by unfold n; omega)
    refine ⟨n+1,List.mem_append_right _ (List.mem_append_right _ ?_)⟩
    exact List.mem_flatMap.mpr ⟨a,a',List.mem_flatMap.mpr ⟨b,b',
      List.mem_flatMap.mpr ⟨c,c',List.mem_map.mpr ⟨d,d',rfl⟩⟩⟩⟩

end FrontierResearch.Family
