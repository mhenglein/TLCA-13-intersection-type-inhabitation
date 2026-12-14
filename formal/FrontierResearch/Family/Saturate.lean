import FrontierResearch.Family.Matrix

namespace FrontierResearch.Family
open Rules Ty
variable {s : Sys}

namespace Axes
variable (axes : Axes)
open Matrix
variable (z : Kit s) {M N : Matrix s}

/-- A gate has either a witness or a pair of witnesses for some mask. -/
def Done (M : Matrix s) : Cell → Prop
  | .atom _ => True
  | .gate a b c d => M.Solves ((Cell.gate a b c d).run z ∘ axes.read) ∨
      ∃ x, M.Solves (pick x (a.run z ∘ axes.read) (c.run z ∘ axes.read)) ∧
        M.Solves (pick x (b.run z ∘ axes.read) (d.run z ∘ axes.read))

theorem keep (e : M.Ext N) {t : Cell} (h : Done axes z M t) : Done axes z N t := by
  cases t with
  | atom _ => exact True.intro
  | gate a b c d =>
    rcases h with h | ⟨x,f,g⟩
    · exact Or.inl (e _ h)
    · exact Or.inr ⟨x,e _ f,e _ g⟩

theorem one (l : M.Lost) (t : Cell) :
    ∃ N, M.Ext N ∧ N.Lost ∧ Done axes z N t := by
  cases t with
  | atom _ => exact ⟨M,.refl _,l,True.intro⟩
  | gate a b c d =>
    by_cases f : M.Solves ((Cell.gate a b c d).run z ∘ axes.read)
    · exact ⟨M,.refl _,l,Or.inl f⟩
    obtain ⟨N,x,e,u,v,w⟩ := extend f (axes.small z a) (axes.small z b) (axes.small z c) (axes.small z d)
    exact ⟨N,e,u,Or.inr ⟨x,v,w⟩⟩

theorem sweep (l : M.Lost) (L : List Cell) :
    ∃ N, M.Ext N ∧ N.Lost ∧ ∀ t ∈ L, Done axes z N t := by
  induction L generalizing M with
  | nil => exact ⟨M,.refl _,l,by simp⟩
  | cons t ts ih =>
    obtain ⟨N,e,u,p⟩ := one axes z l t
    obtain ⟨O,f,v,q⟩ := ih u
    refine ⟨O,e.trans f,v,?_⟩
    intro x h
    rcases List.mem_cons.mp h with rfl | g
    · exact keep axes z f p
    · exact q x g

theorem chain (l : M.Lost) :
    ∃ T : Nat → Matrix s, T 0 = M ∧ (∀ k, (T k).Lost) ∧
      (∀ i j, i ≤ j → (T i).Ext (T j)) ∧ ∀ t, ∃ k, Done axes z (T k) t := by
  let L := {N : Matrix s // N.Lost}
  have step (n : Nat) (u : L) :
      ∃ v : L, u.val.Ext v.val ∧ ∀ t ∈ batch n, Done axes z v.val t := by
    obtain ⟨N,e,h,d⟩ := sweep axes z u.property (batch n)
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

/-- The extension step selects an ordinary mask. Exclusion works for any
    row choice. Thus the quantifier can range over any family in between. -/
def Law (allow : (Row → Bool) → Prop) (T : Column s → Prop) :=
  ∀ a b c d : Cell, T ((Cell.gate a b c d).run z ∘ axes.read) ↔
    ∀ f : Row → Bool, allow f →
      ¬ (T (fun r => if f r then a.run z (axes.read r) else c.run z (axes.read r)) ∧
         T (fun r => if f r then b.run z (axes.read r) else d.run z (axes.read r)))

theorem complete (l : M.Lost) (allow : (Row → Bool) → Prop) (adm : ∀ x : Mask, allow x.run) :
    ∃ T : Column s → Prop, (∀ X, M.Solves X → T X) ∧ ¬ T (fun _ => w) ∧
      (∀ X Y, (∀ N, M.Ext N → N.Solves X → N.Solves Y) → T X → T Y) ∧
      axes.Law z allow T := by
  obtain ⟨F,start,l,e,u⟩ := axes.chain z l
  let T := fun C => ∃ i, (F i).Solves C
  refine ⟨T,fun X h => ⟨0,start.symm ▸ h⟩,fun ⟨i,h⟩ => l i h,?_,?_⟩
  · rintro X Y h ⟨i,t⟩
    exact ⟨i,h _ (start ▸ e 0 i (Nat.zero_le i)) t⟩
  · intro a b c d
    constructor
    · rintro ⟨i,g⟩ f _ ⟨⟨j,p⟩,⟨k,q⟩⟩
      let m := max i (max j k)
      exact Matrix.exclude_on (A := a.run z ∘ axes.read) (B := b.run z ∘ axes.read)
        (C := c.run z ∘ axes.read) (D := d.run z ∘ axes.read) (l m)
        (e i m (Nat.le_max_left ..) _ g) f
        (e j m (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) _ p)
        (e k m (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) _ q)
    · intro v
      obtain ⟨i,y⟩ := u (.gate a b c d)
      rcases y with g | ⟨x,p,q⟩
      · exact ⟨i,g⟩
      · exact False.elim (v x.run (adm x) ⟨⟨i,p⟩,⟨i,q⟩⟩)

end Axes

namespace Matrix
variable (z : Kit s) {M N : Matrix s}

abbrev Done := Axes.Done direct (s := s)

theorem keep (e : M.Ext N) {t : Cell} (h : Done z M t) : Done z N t :=
  Axes.keep direct z e h

theorem one (l : M.Lost) (t : Cell) :
    ∃ N, M.Ext N ∧ N.Lost ∧ Done z N t :=
  Axes.one direct z l t

theorem sweep (l : M.Lost) (L : List Cell) :
    ∃ N, M.Ext N ∧ N.Lost ∧ ∀ t ∈ L, Done z N t :=
  Axes.sweep direct z l L

theorem chain (l : M.Lost) :
    ∃ T : Nat → Matrix s, T 0 = M ∧ (∀ k, (T k).Lost) ∧
      (∀ i j, i ≤ j → (T i).Ext (T j)) ∧ ∀ t, ∃ k, Done z (T k) t :=
  Axes.chain direct z l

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
  obtain ⟨T,t,_,_,u⟩ := direct.complete z loss
    (fun f => ∃ x : Mask, f = x.run) (fun x => ⟨x,rfl⟩)
  refine ⟨T,t _ ⟨.var 0,Nat.zero_lt_succ _,fun _ => .var rfl⟩,?_⟩
  intro a b c d
  exact (u a b c d).trans ⟨fun h x => h _ ⟨x,rfl⟩,by rintro h _ ⟨x,rfl⟩; exact h x⟩

theorem saturate (z : Kit s) (A : Ty s) (h : ¬ Inhab (arr A w)) :
    ∃ T : Column s → Prop, T (fun _ => A) ∧ UniversalNand z T :=
  saturate_plain z A (fun d => h d.inhab)

end FrontierResearch.Family
