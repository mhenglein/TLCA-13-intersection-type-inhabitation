import FrontierResearch.Tarski.Cells

universe u
namespace FrontierResearch.Tarski
open Boolean
variable {n k : Nat}

/-- A request refers to one indicated pair in one of the tables. -/
structure Request (n : Nat) where
  depth : Fin n
  a : P depth.val
  b : P depth.val

instance : Enum (Request n) where
  items := (List.finRange n).flatMap fun i =>
    (Enum.items (α := P i.val × P i.val)).map fun ab => ⟨i,ab.1,ab.2⟩
  mem := by
    rintro ⟨i,a,b⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,
      List.mem_map.mpr ⟨(a,b),Enum.mem _,rfl⟩⟩

namespace Request
def Asked (g : Request n) (s : P n) :=
  allows (view (g.depth.val+1) n g.depth.isLt s) g.a g.b

def Fits (g : Request n) (x y : P n) :=
  view g.depth.val n (Nat.le_of_lt g.depth.isLt) x = g.a ∧
  view g.depth.val n (Nat.le_of_lt g.depth.isLt) y = g.b

instance (g : Request n) (s : P n) : Decidable (g.Asked s) := by unfold Asked; infer_instance
instance (g : Request n) (x y : P n) : Decidable (g.Fits x y) := by unfold Fits; infer_instance

theorem fits_empty (g : Request n) (h : g.Asked (empty n)) : g.Fits (empty n) (empty n) := by
  unfold Asked at h
  rw [view_empty,empty_iff] at h
  unfold Fits
  rw [view_empty]
  exact ⟨h.1.symm,h.2.symm⟩

/-- Distribute a pending request across the next two subtrees. -/
theorem send (g : Request n) (x y : P n) :
    ∃ l r : Request n, g.Asked (plus n x y) →
      l.Asked x ∧ r.Asked y ∧
      ∀ a b c d, l.Fits a b → r.Fits c d → g.Fits (plus n a c) (plus n b d) := by
  by_cases h : g.Asked (plus n x y)
  · unfold Asked at h
    rw [view_plus,plus_iff] at h
    obtain ⟨i,j,k,l,f,t,a,b⟩ := h
    refine ⟨⟨g.depth,i,j⟩,⟨g.depth,k,l⟩,fun _ => ⟨f,t,?_⟩⟩
    intro u v w z s e
    unfold Fits
    rw [view_plus,view_plus,s.1,s.2,e.1,e.2]
    exact ⟨a,b⟩
  · exact ⟨g,g,fun p => False.elim (h p)⟩
end Request

/-- Each lower-depth request must have a cut at full depth with both
    children in the proposed support. The other tests are intrinsic to x. -/
def Local (mem : P n → Prop) (x : P n) :=
  (pos n x = false → x = empty n) ∧
  (∀ i : Fin n, let y := view (i.val+1) n i.isLt x
                allows y (prev y) (empty i.val) ∧ allows y (empty i.val) (prev y)) ∧
  (∀ g : Request n, g.Asked x →
    ∃ a b, mem a ∧ mem b ∧ plus n a b = x ∧ g.Fits a b)

instance (mem : P n → Prop) [DecidablePred mem] (x : P n) : Decidable (Local mem x) := by
  unfold Local
  infer_instance

theorem Local.mono {S T : P n → Prop} {x} (h : Local S x)
    (sub : ∀ s, S s → T s) : Local T x := by
  refine ⟨h.1,h.2.1,?_⟩
  intro g a
  obtain ⟨x,y,f,t,e,r⟩ := h.2.2 g a
  exact ⟨x,y,sub x f,sub y t,e,r⟩

def Supported (S : P n → Bool) : Prop :=
  S (empty n) = true ∧ ∀ x, S x = true → Local (fun a => S a = true) x

instance (S : P n → Bool) : Decidable (Supported S) := by unfold Supported; infer_instance

def possible (x : P n) : Bool := decide (∃ S, Supported S ∧ S x = true)

theorem possible_iff (x : P n) :
    possible x = true ↔ ∃ S, Supported S ∧ S x = true := decide_eq_true_iff

theorem mark_possible (B : BA.{u}) (x : B.El) :
    possible (mark B n x) = true := by
  classical
  let S (s : P n) := decide (∃ y, mark B n y = s)
  have mem (y) : S (mark B n y) = true := decide_eq_true ⟨y,rfl⟩
  apply (possible_iff _).mpr
  refine ⟨S,⟨?_,?_⟩,mem x⟩
  · rw [← mark_empty B]
    exact mem _
  intro s hs
  obtain ⟨y,rfl⟩ := of_decide_eq_true hs
  refine ⟨?_,?_,?_⟩
  · intro h
    by_cases e : y = B.zero
    · rw [e,mark_empty]
    · exact False.elim (Bool.noConfusion (h.symm.trans ((pos_mark B).mpr e)))
  · intro i
    dsimp only
    rw [view_mark]
    have f : B.inf y (B.compl B.one) = B.zero := by
      have e := B.inf_compl B.one
      rw [B.inf_comm,B.inf_one] at e
      rw [e,B.inf_zero]
    have g : B.inf y (B.compl B.zero) = y := by
      have e := B.sup_compl B.zero
      rw [B.sup_comm,B.sup_zero] at e
      rw [e,B.inf_one]
    exact ⟨(mark_iff B).mpr ⟨B.one,by rw [B.inf_one];rfl,by rw [f,mark_empty]⟩,
      (mark_iff B).mpr ⟨B.zero,by rw [B.inf_zero,mark_empty],by rw [g];rfl⟩⟩
  · intro g hg
    unfold Request.Asked at hg
    rw [view_mark,mark_iff] at hg
    obtain ⟨z,a,b⟩ := hg
    exact ⟨_,_,mem _,mem _,cut_sum B n y z,by unfold Request.Fits;rw [view_mark,view_mark];exact ⟨a,b⟩⟩

end FrontierResearch.Tarski
