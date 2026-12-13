import FrontierResearch.Compiler.Conversion

namespace FrontierResearch.Compiler
open Computability Recursive.Syntax OneAtom
open Recognition (termTree)
open Recognition.Curry (read read_raw)
variable {M : Model} {p : Nat → Prop} {L H : Theory} {k : Tree} {R : Relation}

def curry (L H : Theory) : Theory :=
  common ++ L ++ projections ++ conversions ++ H

def curryMeaning (p : Nat → Prop) (r : Implements H k R) : Meaning Ty :=
  ⟨read,All p,fun _ _ => False,r.rel,fun j => Local p (r.rel j),r.extra⟩

theorem curry_sound (l : Presents p L) (r : Implements H k R) :
    Models (curryMeaning p r).interpret (curry L H) := by
  simp only [curry,models_append]
  exact ⟨⟨⟨⟨common_sound _ ⟨Local.var,Local.lam,Local.app,Local.both⟩,
    l.sound _ rfl rfl⟩,projections_sound _ fun _ _ d => ⟨Local.left d,Local.right d⟩⟩,
    conversions_sound _ Local.conv⟩,r.sound _ _ _⟩

theorem curry_complete (l : Presents p L) (r : Implements H k R)
    {Γ m A} (h : Models M (curry L H)) (d : Local p R Γ m A) :
    M (typing k (pack rawCode Γ) (termTree m) (rawCode A)) := by
  simp only [curry,models_append] at h
  obtain ⟨⟨⟨⟨basic,alph⟩,proj⟩,conv⟩,rel⟩ := h
  have t := build basic
  induction d with
  | var e a => exact t.var (t.lookup rawCode e) (l.complete alph a)
  | lam a _ f => exact t.lam (l.complete alph a) f
  | app _ _ f g => exact t.app f g
  | both _ _ f g => exact t.both f g
  | left _ f => exact (project proj f).1
  | right _ f => exact (project proj f).2
  | conv _ e a f => exact changeType conv f (r.complete rel e) (l.complete alph a)

theorem curry_build (L H) : Build (Prov (curry L H)) := by
  have h := Prov.model (curry L H)
  unfold curry at h
  simp only [models_append] at h
  exact build h.1.1.1.1

theorem curry_candidate [DecidablePred p] (l : Presents p L) (r : Implements H k R)
    (c : Recognition.Curry.Conversion R) (A m) :
    candidate (curry L H) k (rawCode A) m ↔ ∃ n, Recognition.Curry.candidate p c A n = some m := by
  rw [Recognition.Curry.candidate_iff]
  constructor
  · intro d
    have e : Local p (r.rel k) [] m (read (rawCode A)) :=
      (candidate_sound (curry_sound l r) d).2
    rwa [read_raw,r.atInput] at e
  · intro d
    have sc := wellScoped (forget (fun _ _ x => x) d)
    exact ⟨(curry_build L H).closed sc,curry_complete l r (Prov.model _) d⟩

theorem curry_iff (l : Presents p L) (r : Implements H k R) (A : Ty) :
    Prov (curry L H) (goal k (rawCode A)) ↔ InAlphabet p R A := by
  constructor
  · intro d
    have e : InAlphabet p (r.rel k) (read (rawCode A)) := Prov.sound (curry_sound l r) d
    rwa [read_raw,r.atInput] at e
  · rintro ⟨m,sc,d⟩
    have t := curry_build L H
    exact t.finish (t.closed sc) (curry_complete l r (Prov.model _) d)

end FrontierResearch.Compiler
