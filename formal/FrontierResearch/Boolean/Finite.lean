import FrontierResearch.Boolean.Paths

namespace FrontierResearch.Boolean
open Rules Ty Sys

/-- Explicit covering lists. A list may repeat entries. -/
def Small (α : Type) := ∃ l : List α, ∀ x, x ∈ l

theorem small_sub {α : Type} {l : List α} : Small { a // a ∈ l } :=
  ⟨l.attach,fun x => List.mem_attach _ x⟩

theorem small_fin (n : Nat) : Small (Fin n) :=
  ⟨List.finRange n,fun x => List.mem_finRange x⟩

theorem small_sigma {α : Type} {β : α → Type}
    (ha : Small α) (hb : ∀ i, Small (β i)) : Small (Sigma β) := by
  obtain ⟨l,h⟩ := ha
  obtain ⟨f,k⟩ := Classical.axiomOfChoice hb
  refine ⟨l.flatMap (fun i => (f i).map (fun b => Sigma.mk i b)),?_⟩
  rintro ⟨i,b⟩
  exact List.mem_flatMap.mpr ⟨i,h i,List.mem_map.mpr ⟨b,k i b,rfl⟩⟩

theorem small_fun {α : Type} {β : α → Type}
    (ha : Small α) (hb : ∀ i, Small (β i)) : Small ((i : α) → β i) := by
  classical
  by_cases e : Nonempty ((i : α) → β i)
  · obtain ⟨defaultFn⟩ := e
    obtain ⟨l,h⟩ := ha
    have part (xs : List α) :
        ∃ fs : List ((i : α) → β i), ∀ (f : ∀ i, β i), ∃ g ∈ fs, ∀ i ∈ xs, g i = f i := by
      induction xs with
      | nil => exact ⟨[defaultFn],fun _ => ⟨defaultFn,by simp,by simp⟩⟩
      | cons a xs ih =>
        obtain ⟨gs,q⟩ := ih
        obtain ⟨bs,v⟩ := hb a
        let upd (g : ∀ i, β i) (b : β a) (i : α) : β i :=
          if e : a = i then e ▸ b else g i
        refine ⟨gs.flatMap (fun g => bs.map (upd g)),?_⟩
        intro f
        obtain ⟨g,hg,eq⟩ := q f
        refine ⟨upd g (f a),List.mem_flatMap.mpr
          ⟨g,hg,List.mem_map.mpr ⟨f a,v _,rfl⟩⟩,?_⟩
        intro i hi
        by_cases u : a = i
        · subst i; simp [upd]
        · simp only [upd,dif_neg u]
          exact eq i ((List.mem_cons.mp hi).resolve_left (Ne.symm u))
    obtain ⟨fs,y⟩ := part l
    refine ⟨fs,?_⟩
    intro f
    obtain ⟨g,hg,eq⟩ := y f
    exact (funext (fun i => eq i (h i))) ▸ hg
  · exact ⟨[],fun f => False.elim (e ⟨f⟩)⟩

noncomputable def Rows.ofSmall {α : Type} (h : Small α) (v : α) : Rows :=
  ⟨α,v,Classical.choose h,Classical.choose_spec h⟩


end FrontierResearch.Boolean
