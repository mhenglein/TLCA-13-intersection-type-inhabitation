import FrontierResearch.Boolean.Witness
import FrontierResearch.Boolean.Finite

namespace FrontierResearch.Boolean
open Rules Ty Sys

structure Matrix where
  rows : Rows
  width : Nat
  ctx : rows.I → List S
  len : ∀ i, (ctx i).length = width

namespace Matrix
abbrev I (M : Matrix) := M.rows.I
abbrev Col (M : Matrix) := M.I → S

/-- One term, scoped at the common width, works in every row. -/
def Solves (M : Matrix) (C : M.Col) :=
  ∃ m : Tm, Scoped M.width m ∧ ∀ r, Has (M.ctx r) m (C r)

def Lost (M : Matrix) := ¬ M.Solves (fun _ => w)

def Present (M : Matrix) (C : M.Col) :=
  (∀ r, C r = T) ∨ ∃ i < M.width, ∀ r, C r = slot (M.ctx r) i

def Extends (M N : Matrix) (f : N.I → M.I) :=
  ∀ C, M.Present C → N.Present (C ∘ f)

/-- A selection whose domain columns are already present in this matrix. -/
def Opens (M : Matrix) (C : M.Col) :=
  ∃ p : M.I → Path, (∀ r, p r ∈ paths (C r)) ∧
    ∀ k, M.Present (fun r => slot (p r) k)

variable {M N B : Matrix} {C : M.Col}

theorem survive {f : N.I → M.I} (e : M.Extends N f) (a : M.Opens C) :
    N.Opens (C ∘ f) := by
  obtain ⟨p,h,g⟩ := a
  exact ⟨p ∘ f,fun r => h (f r),fun k => e _ (g k)⟩

theorem refine_loss (l : ¬ M.Solves C) :
    ∃ (N : Matrix) (f : N.I → M.I), N.Lost ∧ M.Extends N f ∧ N.Opens (C ∘ f) := by
  let n := M.rows.bound (fun r => arity (C r))
  have len : ∀ r, arity (C r) ≤ n := M.rows.le_bound _
  let R := (r : M.I) × {p // p ∈ paths (C r)}
  have u : Small R := small_sigma ⟨M.rows.all,M.rows.covers⟩ (fun _ => small_sub)
  have lift (m : Tm) (s : Scoped (M.width+n) m)
      (v : ∀ r : R, Has (extend n r.2.val (M.ctx r.1)) m w) : M.Solves C :=
    ⟨bind n m,bound_scope s,fun r => close_paths (len r) (fun p hp => v ⟨r,p,hp⟩)⟩
  have ne : Nonempty R := by
    apply Classical.byContradiction
    intro e
    exact l (lift ident (Nat.zero_lt_succ _) (fun r => False.elim (e ⟨r⟩)))
  obtain ⟨x⟩ := ne
  let N : Matrix := ⟨Rows.ofSmall u x,M.width+n,
    fun (r : R) => extend n r.2.val (M.ctx r.1),
    fun r => by rw [extend_len,M.len]⟩
  refine ⟨N,fun (r : R) => r.1,?_,?_,?_⟩
  · rintro ⟨m,s,v⟩
    exact l (lift m s v)
  · intro D h
    rcases h with a | ⟨i,b,g⟩
    · exact .inl (fun r => a _)
    · refine .inr ⟨i+n,Nat.add_lt_add_right b n,?_⟩
      intro r
      exact (g r.1).trans (old _ _ _ _).symm
  · refine ⟨fun (r : R) => r.2.val,fun r => r.2.property,?_⟩
    intro k
    by_cases e : k < n
    · refine .inr ⟨n-(k+1),show n-(k+1) < M.width + n by omega,?_⟩
      intro r
      exact (fresh _ r.2.val _ k e).symm
    · refine .inl (fun r => long_slot ?_)
      exact Nat.le_trans (path_length r.2.property)
        (Nat.le_trans (len r.1) (Nat.le_of_not_lt e))

theorem avoid (l : M.Lost) (a : M.Present C)
    (p : M.I → Path) (h : ∀ r, p r ∈ paths (C r)) :
    ∃ k, ¬ M.Solves (fun r => slot (p r) k) := by
  rcases a with t | ⟨i,b,g⟩
  · have v := h M.rows.point
    simp [t,T,paths] at v
  apply Classical.byContradiction
  intro e
  have all (k : Nat) : M.Solves (fun r => slot (p r) k) :=
    Classical.byContradiction (fun f => e ⟨k,f⟩)
  obtain ⟨args,d⟩ := Classical.axiomOfChoice all
  let n := M.rows.bound (fun r => (p r).length)
  apply l
  refine ⟨spine n (.var i) args,spine_scope n b (fun k => (d k).1),?_⟩
  intro r
  have v : (M.ctx r)[i]? = some (C r) := by
    rw [g,slot,List.getElem?_eq_getElem (by rw [M.len]; exact b)]
    rfl
  exact apply_spine (p := p r) (.sub (.var v) (to_chain (h r)))
    (M.rows.le_bound (fun r => (p r).length) r) (fun k => (d k).2 r)


/-- There are only finitely many variable/path choices at one stage. -/
abbrev Move (M : Matrix) :=
  (i : Fin M.width) × ((r : M.I) → {p // p ∈ paths (slot (M.ctx r) i.val)})

theorem moves (M : Matrix) : Small M.Move :=
  small_sigma (small_fin _) (fun _ =>
    small_fun ⟨M.rows.all,M.rows.covers⟩ (fun _ => small_sub))

def Handled (M N : Matrix) (f : N.I → M.I) (m : M.Move) :=
  ∃ k, N.Opens (fun r => slot (m.2 (f r)).val k)

/-- Address the old choices one at a time. Pull all earlier answers forward. -/
theorem batch (l : M.Lost) (ms : List M.Move) :
    ∃ (N : Matrix) (f : N.I → M.I), N.Lost ∧ M.Extends N f ∧
      ∀ m ∈ ms, M.Handled N f m := by
  induction ms with
  | nil => exact ⟨M,id,l,fun _ h => h,by simp⟩
  | cons m ms ih =>
    obtain ⟨N,f,a,e,g⟩ := ih
    have u := e (fun r => slot (M.ctx r) m.1.val)
      (.inr ⟨m.1.val,m.1.isLt,fun _ => rfl⟩)
    obtain ⟨k,b⟩ := avoid a u (fun r => (m.2 (f r)).val) (fun r => (m.2 _).property)
    obtain ⟨D,j,y,t,q⟩ := refine_loss b
    refine ⟨D,f ∘ j,y,fun C h => t _ (e C h),?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | r
    · exact ⟨k,q⟩
    · obtain ⟨n,o⟩ := g z r
      exact ⟨n,survive t o⟩

def Responds (M N : Matrix) (f : N.I → M.I) :=
  ∀ C, M.Present C → ∀ p : M.I → Path, (∀ r, p r ∈ paths (C r)) →
    ∃ k, N.Opens (fun r => slot (p (f r)) k)

theorem next (l : M.Lost) :
    ∃ (N : Matrix) (f : N.I → M.I), N.Lost ∧ M.Extends N f ∧ M.Responds N f := by
  obtain ⟨ms,b⟩ := moves M
  obtain ⟨N,f,h,e,u⟩ := batch l ms
  refine ⟨N,f,h,e,?_⟩
  intro C v p d
  rcases v with g | ⟨i,x,g⟩
  · have a := d M.rows.point
    simp [g,T,paths] at a
  · let m : M.Move := ⟨⟨i,x⟩,fun r => ⟨p r,by rw [← g]; exact d r⟩⟩
    exact u m (b m)

end Matrix

end FrontierResearch.Boolean
