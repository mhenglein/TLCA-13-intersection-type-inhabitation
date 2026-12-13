import FrontierResearch.Rules

namespace FrontierResearch.Boolean
open Rules Ty Sys

abbrev S := Ty Sc
abbrev Path := List S
def T : S := top trivial

/-- Each path is a list of argument types ending implicitly in ω. -/
def paths : S → List Path
  | w => [[]]
  | top _ | phi _ => []
  | meet A B => paths A ++ paths B
  | arr A B => (paths B).map (A :: ·)

def slot (p : Path) (k : Nat) : S := p[k]?.getD T

@[simp] theorem empty_slot (k : Nat) : slot [] k = T := by simp [slot]
@[simp] theorem first_slot (a : S) (p : Path) : slot (a :: p) 0 = a := rfl
@[simp] theorem later_slot (a : S) (p : Path) (k : Nat) :
    slot (a :: p) (k+1) = slot p k := rfl

def rank : S → Nat
  | w => 1
  | top _ | phi _ => 0
  | meet A B => max (rank A) (rank B)
  | arr A B => max (rank A + 1) (rank B)

variable {A B : S} {p : Path}

theorem smaller (h : p ∈ paths A) (k : Nat) : rank (slot p k) < rank A := by
  induction A generalizing p k with
  | w =>
    simp only [paths,List.mem_singleton] at h
    subst p; rw [empty_slot]; exact Nat.zero_lt_succ _
  | phi _ | top _ => simp [paths] at h
  | meet X Y i j =>
    simp only [paths,List.mem_append] at h
    cases h with
    | inl l => exact Nat.lt_of_lt_of_le (i l k) (Nat.le_max_left ..)
    | inr r => exact Nat.lt_of_lt_of_le (j r k) (Nat.le_max_right ..)
  | arr X Y _ j =>
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp h
    cases k with
    | zero => exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left ..)
    | succ k => exact Nat.lt_of_lt_of_le (j m k) (Nat.le_max_right ..)

/-- Projection through subsumption, allowing any number of trailing Ω inputs. -/
theorem project (u : Sub A B) (h : p ∈ paths B) :
    ∃ q ∈ paths A, ∀ k, Sub (slot p k) (slot q k) := by
  induction u generalizing p with
  | refl => exact ⟨_,h,fun _ => .refl⟩
  | trans _ _ i j =>
    obtain ⟨q,v,f⟩ := j h
    obtain ⟨r,a,g⟩ := i v
    exact ⟨r,a,fun k => .trans (f k) (g k)⟩
  | left => exact ⟨_,List.mem_append_left _ h,fun _ => .refl⟩
  | right => exact ⟨_,List.mem_append_right _ h,fun _ => .refl⟩
  | pair _ _ i j => exact (List.mem_append.mp h).elim i j
  | @variance a b c d v _ _ j =>
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨r,n,f⟩ := j m
    refine ⟨_,List.mem_map.mpr ⟨_,n,rfl⟩,?_⟩
    intro k
    cases k with
    | zero => exact v
    | succ k => exact f k
  | dist =>
    refine ⟨p,?_,fun _ => .refl⟩
    simpa only [paths,List.map_append] using h
  | greatest _ | etaTop _ => simp [paths] at h
  | scIn _ _ =>
    simp [paths] at h
    subst p
    refine ⟨[T],by simp [paths,T],?_⟩
    intro k
    cases k <;> simp only [empty_slot,first_slot,later_slot] <;> exact .refl
  | scOut _ _ =>
    simp [paths] at h
    subst p
    refine ⟨[],by simp [paths],?_⟩
    intro k
    rw [empty_slot]; exact .greatest (show Universal Sc from trivial)
  | wPhi q | phiIn q | phiOut q | hlIn q _ | hlOut q _ | iIn q _ | iOut q _ =>
    exact False.elim (q rfl)

/-- The finite domains are indexed by concrete rows, not by a cardinal bound. -/
structure Rows where
  I : Type
  point : I
  all : List I
  covers : ∀ i, i ∈ all

def Rows.bound (R : Rows) (f : R.I → Nat) := (R.all.map f).foldr max 0

theorem Rows.le_bound (R : Rows) (f : R.I → Nat) (i : R.I) :
    f i ≤ R.bound f := by
  have h : f i ∈ R.all.map f := List.mem_map.mpr ⟨i,R.covers i,rfl⟩
  unfold bound
  generalize R.all.map f = l at *
  induction l with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.mp h with e | h
    · rw [e]; exact Nat.le_max_left ..
    · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

end FrontierResearch.Boolean
