import FrontierResearch.Family.Matrix

namespace FrontierResearch.Family
open Rules Ty
variable {s : Sys}

namespace Matrix
variable (z : Kit s) {M N : Matrix s}

/-- A gate has either a witness or a pair of witnesses for some mask. -/
def Done (M : Matrix s) : Cell → Prop
  | .atom _ => True
  | .gate a b c d => M.Solves ((Cell.gate a b c d).run z) ∨
      ∃ x, M.Solves (pick x (a.run z) (c.run z)) ∧ M.Solves (pick x (b.run z) (d.run z))

theorem keep (e : M.Ext N) {t : Cell} (h : Done z M t) : Done z N t := by
  cases t with
  | atom _ => exact True.intro
  | gate a b c d =>
    rcases h with h | ⟨x,f,g⟩
    · exact Or.inl (e _ h)
    · exact Or.inr ⟨x,e _ f,e _ g⟩

theorem one (l : M.Lost) (t : Cell) :
    ∃ N, M.Ext N ∧ N.Lost ∧ Done z N t := by
  cases t with
  | atom _ => exact ⟨M,.refl _,l,True.intro⟩
  | gate a b c d =>
    by_cases f : M.Solves ((Cell.gate a b c d).run z)
    · exact ⟨M,.refl _,l,Or.inl f⟩
    obtain ⟨N,x,e,u,v,w⟩ := extend f (a.small z) (b.small z) (c.small z) (d.small z)
    exact ⟨N,e,u,Or.inr ⟨x,v,w⟩⟩

theorem sweep (l : M.Lost) (L : List Cell) :
    ∃ N, M.Ext N ∧ N.Lost ∧ ∀ t ∈ L, Done z N t := by
  induction L generalizing M with
  | nil => exact ⟨M,.refl _,l,by simp⟩
  | cons t ts ih =>
    obtain ⟨N,e,u,p⟩ := one z l t
    obtain ⟨O,f,v,q⟩ := ih u
    refine ⟨O,e.trans f,v,?_⟩
    intro x h
    rcases List.mem_cons.mp h with rfl | g
    · exact keep z f p
    · exact q x g

theorem chain (l : M.Lost) :
    ∃ T : Nat → Matrix s, T 0 = M ∧ (∀ k, (T k).Lost) ∧
      (∀ i j, i ≤ j → (T i).Ext (T j)) ∧ ∀ t, ∃ k, Done z (T k) t := by
  let L := {N : Matrix s // N.Lost}
  have step (n : Nat) (u : L) :
      ∃ v : L, u.val.Ext v.val ∧ ∀ t ∈ batch n, Done z v.val t := by
    obtain ⟨N,e,h,d⟩ := sweep z u.property (batch n)
    exact ⟨⟨N,h⟩,e,d⟩
  let T : Nat → L := Nat.rec ⟨M,l⟩ (fun i u => (step i u).choose)
  refine ⟨fun i => (T i).val,rfl,fun i => (T i).property,?_,?_⟩
  · intro i j h
    induction h with
    | refl => exact Ext.refl _
    | @step j _ f => exact f.trans (step j (T j)).choose_spec.1
  · intro t
    obtain ⟨i,u⟩ := enumerates t
    exact ⟨i+1,(step i (T i)).choose_spec.2 t u⟩

end Matrix

def UniversalNand (z : Kit s) (T : Column s → Prop) :=
  ∀ a b c d : Cell, T ((Cell.gate a b c d).run z) ↔
    ∀ x, ¬ (T (pick x (a.run z) (c.run z)) ∧ T (pick x (b.run z) (d.run z)))

/-- No computable choice of the losing steps is used or required. -/
theorem saturate_plain (z : Kit s) (A : Ty s) (h : ¬ Plain (arr A w)) :
    ∃ T : Column s → Prop, T (fun _ => A) ∧ UniversalNand z T := by
  let M : Matrix s := ⟨1,fun _ => [A],fun _ => rfl,small_const [A]⟩
  have loss : M.Lost := by
    rintro ⟨t,sc,d⟩
    exact h ⟨.lam t,sc,.lam (d (fun _ => true))⟩
  obtain ⟨F,start,l,e,u⟩ := Matrix.chain z loss
  let T := fun C => ∃ i, (F i).Solves C
  refine ⟨T,⟨0,?_⟩,?_⟩
  · rw [start]
    exact ⟨.var 0,Nat.zero_lt_succ _,fun _ => .var rfl⟩
  · intro a b c d
    constructor
    · rintro ⟨i,g⟩ x ⟨⟨j,p⟩,⟨k,q⟩⟩
      let m := max i (max j k)
      exact Matrix.exclude (l m)
        (e i m (by unfold m; omega) _ g) x
        (e j m (by unfold m; omega) _ p)
        (e k m (by unfold m; omega) _ q)
    · intro v
      obtain ⟨i,y⟩ := u (.gate a b c d)
      rcases y with g | ⟨x,p,q⟩
      · exact ⟨i,g⟩
      · exact False.elim (v x ⟨⟨i,p⟩,⟨i,q⟩⟩)

theorem saturate (z : Kit s) (A : Ty s) (h : ¬ Inhab (arr A w)) :
    ∃ T : Column s → Prop, T (fun _ => A) ∧ UniversalNand z T :=
  saturate_plain z A (fun d => h d.inhab)

end FrontierResearch.Family
