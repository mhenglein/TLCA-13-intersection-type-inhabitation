import FrontierResearch.Recognition.Raw
import FrontierResearch.Regular

namespace FrontierResearch.Recognition.RecursiveRegular
open Recursive.Syntax Regular
variable {b : Nat} {d : Table b} {A B X Y : Ty}

/- Only the roots, table bodies below b and their subterms can arise. -/
def subterms : Ty → List Ty
  | .atom i => [.atom i]
  | .arr x y => .arr x y :: (subterms x ++ subterms y)
  | .meet x y => .meet x y :: (subterms x ++ subterms y)

theorem self_mem (x : Ty) : x ∈ subterms x := by cases x <;> simp [subterms]

theorem trans_mem {z : Ty} (h : X ∈ subterms z) (e : Y ∈ subterms X) : Y ∈ subterms z := by
  induction z with
  | atom i => simp [subterms] at h; exact h ▸ e
  | arr a c f g | meet a c f g =>
    simp only [subterms, List.mem_cons, List.mem_append] at h ⊢
    rcases h with rfl | u | v
    · simpa only [subterms, List.mem_cons, List.mem_append] using e
    · exact .inr (.inl (f u))
    · exact .inr (.inr (g v))

def nodes (d : Table b) (A B : Ty) :=
  (A :: B :: (List.range b).map d.body).flatMap subterms

theorem closed (h : X ∈ nodes d A B) (e : Y ∈ subterms (expose d X)) :
    Y ∈ nodes d A B := by
  have root : expose d X ∈ nodes d A B := by
    cases X with
    | atom i =>
      by_cases hi : i < b
      · rw [expose, if_pos hi]
        exact List.mem_flatMap.mpr ⟨d.body i, by simp; exact .inr (.inr ⟨i,hi,rfl⟩), self_mem _⟩
      · simpa [expose,hi] using h
    | arr | meet => exact h
  obtain ⟨z,hz,k⟩ := List.mem_flatMap.mp root
  exact List.mem_flatMap.mpr ⟨z,hz,trans_mem k e⟩

abbrev Pairs := List (Ty × Ty)
def related (ps : Pairs) (x y : Ty) := (x,y) ∈ ps

def matchesPair (ps : Pairs) : Ty → Ty → Bool
  | .atom i, .atom j => decide (i = j)
  | .arr a c, .arr x y | .meet a c, .meet x y =>
    decide ((a,x) ∈ ps ∧ (c,y) ∈ ps)
  | _, _ => false

theorem match_sound {ps : Pairs} (h : matchesPair ps X Y = true) : Layer (related ps) X Y := by
  cases X <;> cases Y <;> simp [matchesPair] at h
  · cases h; exact .leaf _
  · exact .arr h.1 h.2
  · exact .meet h.1 h.2

def keep (d : Table b) (ps : Pairs) (p : Ty × Ty) : Bool :=
  matchesPair ps (expose d p.1) (expose d p.2)

/-- Each strict round removes at least one pair. The fuel bounds all such rounds. -/
def prune (d : Table b) : Nat → Pairs → Pairs
  | 0, ps => ps
  | n+1, ps =>
    let qs := ps.filter (keep d ps)
    if ps.length ≤ qs.length then ps else prune d n qs

theorem stable (d : Table b) (n : Nat) (ps : Pairs) (bound : ps.length ≤ n) :
    Bisim d (related (prune d n ps)) := by
  induction n generalizing ps with
  | zero =>
    have : ps = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this,Bisim,related,prune]
  | succ n ih =>
    rw [prune]
    split
    · rename_i h
      have eq := List.filter_sublist.eq_of_length_le h
      exact fun x y r => match_sound (List.filter_eq_self.mp eq (x,y) r)
    · exact ih _ (by omega)

/-- Every bisimulation restricted to the nodes survives every round. -/
def Covers (d : Table b) (A B : Ty) (R : Ty → Ty → Prop) (ps : Pairs) :=
  ∀ {x y}, x ∈ nodes d A B → y ∈ nodes d A B → R x y → (x,y) ∈ ps

theorem preserved {R} (bis : Bisim d R) (n : Nat) (ps : Pairs) (h : Covers d A B R ps) :
    Covers d A B R (prune d n ps) := by
  induction n generalizing ps with
  | zero => exact h
  | succ n ih =>
    rw [prune]
    split
    · exact h
    apply ih
    intro x y hx hy r
    refine List.mem_filter.mpr ⟨h hx hy r, ?_⟩
    change matchesPair ps (expose d x) (expose d y) = true
    have child {u v} (e : u ∈ subterms (expose d x)) (f : v ∈ subterms (expose d y))
        (s : R u v) := h (closed hx e) (closed hy f) s
    have l := bis x y r
    generalize expose d x = a at child l ⊢
    generalize expose d y = c at child l ⊢
    cases l with
    | leaf => simp [matchesPair]
    | arr r s | meet r s =>
      simp only [matchesPair, decide_eq_true_eq]
      exact ⟨child (by simp [subterms, self_mem]) (by simp [subterms, self_mem]) r,
             child (by simp [subterms, self_mem]) (by simp [subterms, self_mem]) s⟩

def initial (xs : List Ty) := xs.flatMap (fun x => xs.map (fun y => (x,y)))

def equal (d : Table b) (A B : Ty) : Bool :=
  let ps := initial (nodes d A B)
  decide ((A,B) ∈ prune d ps.length ps)

theorem equal_iff (d : Table b) (A B : Ty) : equal d A B = true ↔ TreeEq d A B := by
  let ps := initial (nodes d A B)
  unfold equal
  simp only [decide_eq_true_eq]
  constructor
  · exact fun r => ⟨_, stable d ps.length ps (Nat.le_refl _), r⟩
  · rintro ⟨R,bis,r⟩
    have start : Covers d A B R ps := by
      intro x y hx hy _
      exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩
    exact preserved bis ps.length ps start
      (List.mem_flatMap.mpr ⟨A,by simp,self_mem _⟩)
      (List.mem_flatMap.mpr ⟨B,by simp,self_mem _⟩) r

theorem controls :
    equal twins (.atom 0) (.atom 1) = true ∧
    equal twins (.arr (.atom 0) (.atom 2)) (.arr (.atom 1) (.atom 3)) = false := by
  simp [equal_iff,twins_equal,mixed_different, Bool.eq_false_iff]

end FrontierResearch.Recognition.RecursiveRegular
