import FrontierResearch.Compiler.RuleStep

namespace FrontierResearch.Compiler
open Computability
namespace Verification

/- A pending word is read as a forest, without length fields. -/
inductive Solvable (L : Theory) : Word → Prop where
  | nil : Solvable L []
  | cons : Prov L a → Solvable L t → Solvable L (serialize a ++ t)

variable {x w s p e q : Word} {L : Theory}

theorem first_unique {a b : Tree} {u v}
    (h : serialize a ++ u = serialize b ++ v) : a = b ∧ u = v := by
  let n := (serialize a).length + (serialize b).length
  have f := parseFuel_serialize_append a (fuel := n) u (Nat.le_add_right ..)
  rw [h,parseFuel_serialize_append b v (Nat.le_add_left ..)] at f
  cases f
  exact ⟨rfl,rfl⟩

theorem Solvable.split {a} (u : Solvable L (serialize a ++ p)) :
    Prov L a ∧ Solvable L p := by
  generalize eq : serialize a ++ p = v at u
  cases u with
  | nil => cases a <;> simp [serialize] at eq
  | cons d t =>
    obtain ⟨rfl,rfl⟩ := first_unique eq
    exact ⟨d,t⟩

theorem premises (as : List Pat) (f) (u : Solvable L (encoded f as ++ p)) :
    (∀ a ∈ as, Prov L (a.eval f)) ∧ Solvable L p := by
  induction as with
  | nil => exact ⟨by simp,u⟩
  | cons a as ih =>
    simp only [encoded,List.flatMap_cons,List.append_assoc] at u
    obtain ⟨d,t⟩ := u.split
    obtain ⟨hs,hp⟩ := ih t
    exact ⟨List.forall_mem_cons.mpr ⟨d,hs⟩,hp⟩

theorem Rewrites.backward (h : Rewrites L p q) (u : Solvable L q) : Solvable L p := by
  obtain ⟨r,hr,f,t,rfl,rfl⟩ := h
  obtain ⟨d,g⟩ := premises _ _ u
  exact .cons (.step r f hr d) g

/-- Each round spends at least one bit, even for incorrect certificates. -/
def verify (L : Theory) := Cmd.whilePop 2 .done (select L) (select L)

theorem verify_total (L x w s p e) :
    ∃ q v, Run (verify L) (mark x w s p e) (mark x w [] q v) ∧
      (v = [] → q = [] → e = [] ∧ Solvable L p) := by
  cases s with
  | nil =>
    refine ⟨p,e,.whileEmpty rfl (.done _),fun z h => ⟨z,?_⟩⟩
    rw [h]
    exact .nil
  | cons b s =>
    obtain ⟨t,r,g,short,step,h⟩ := select_total L x w s p e
    obtain ⟨q,v,d,k⟩ := verify_total L x w t r g
    refine ⟨q,v,?_,?_⟩
    · cases b
      · apply CExec.whileFalse (w := s) rfl _ d
        simp only [mark,box,frame,put_head,put_tail]
        exact step
      · apply CExec.whileTrue (w := s) rfl _ d
        simp only [mark,box,frame,put_head,put_tail]
        exact step
    · intro z y
      obtain ⟨j,f⟩ := k z y
      exact ⟨(h j).1,(h j).2.backward f⟩
termination_by s.length
decreasing_by exact Nat.lt_succ_of_le short

/-- The script is fixed before choosing the untouched registers or any
    continuation. Thus it can also be kept in a register for enumeration. -/
def CanSolve (L : Theory) (p : Word) :=
  ∃ z : Word, ∀ (x w s q : Word) (out : Regs), Run (verify L) (mark x w s q []) out →
    Run (verify L) (mark x w (z ++ s) (p ++ q) []) out

theorem combine {as : List Pat} {f}
    (d : ∀ a ∈ as, CanSolve L (serialize (a.eval f))) : CanSolve L (encoded f as) := by
  induction as with
  | nil => exact ⟨[],fun _ _ _ _ _ k => k⟩
  | cons a as ih =>
    obtain ⟨u,g⟩ := d a (List.mem_cons_self ..)
    obtain ⟨t,e⟩ := ih (fun b m => d b (List.mem_cons_of_mem _ m))
    refine ⟨u ++ t,?_⟩
    intro x w s q out k
    simp only [encoded,List.flatMap_cons,List.append_assoc]
    exact g x w _ _ out (e x w s q out k)

theorem linearize {a} (d : Prov L a) : CanSolve L (serialize a) := by
  induction d with
  | step r f hr _ ih =>
    obtain ⟨t,g⟩ := combine ih
    obtain ⟨z,m⟩ := select_exact hr f
    refine ⟨false :: (z ++ t),?_⟩
    intro x w s q out k
    rw [List.cons_append,List.append_assoc]
    apply CExec.whileFalse (w := z ++ (t ++ s)) rfl _ (g x w s q out k)
    simp only [mark,box,frame,put_head,put_tail]
    exact m x w (t ++ s) q

theorem verify_exact {a} (d : Prov L a) (x) :
    ∃ w, Run (verify L) (mark x w w (serialize a) []) (store x w) := by
  obtain ⟨w,g⟩ := linearize d
  have r := g x w [] [] (store x w) (.whileEmpty rfl (.done _))
  rw [List.append_nil,List.append_nil] at r
  exact ⟨w,r⟩

end Verification

end FrontierResearch.Compiler
