import FrontierResearch.Compiler.Curry

namespace FrontierResearch.Compiler
open Computability Recursive.Syntax Extensions
open Recognition.Curry (read read_raw)
open Recognition (termTree)
open Rules (Sys)
variable {M : Model} {s : Sys} {H : Theory} {k : Tree} {R : OneAtom.Relation}

def oldCode (a : Rules.Ty s) := rawCode (old a)

def extension (s : Sys) (H : Theory) : Theory :=
  common ++ enlarged s ++ ordered s (atom 4) ++ conversions ++
    structuralRules s (atom 4) ++ constants s oldCode ++ H

def extMeaning (s : Sys) (r : Implements H k R) : Meaning Ty :=
  ⟨read,Legal s,Order s,r.rel,fun j => Has s (r.rel j),r.extra⟩

theorem extension_sound (s : Sys) (r : Implements H k R) :
    Models (extMeaning s r).interpret (extension s H) := by
  simp only [extension,models_append,structural_iff]
  refine ⟨⟨⟨⟨⟨⟨common_sound _ ⟨Has.var,Has.lam,Has.app,Has.both⟩,
    (enlarged_present s).sound _ rfl rfl⟩,ordered_sound _ _ _ Has.sub Has.any⟩,
    conversions_sound _ Has.conv⟩,?_⟩,constants_sound _ ?_⟩,r.sound _ _ _⟩
  · exact ⟨fun h => Order.refl h,fun a b => Order.left a b,fun a b => Order.right a b,
      fun f g => Order.trans f g,fun f g => Order.pair f g,fun f g => Order.variance f g,
      fun a b c => Order.dist a b c,fun u a => Order.greatest u a⟩
  · intro a b e
    change Order s (read (rawCode (old a))) (read (rawCode (old b)))
    rw [read_raw,read_raw]
    exact .base e

theorem ext_order {A B} (a : Models M (enlarged s)) (h : Structural M s (atom 4))
    (f : Models M (constants s oldCode)) (e : Order s A B) :
    M (below (rawCode A) (rawCode B)) := by
  have l : ∀ {A}, Legal s A → M (legal (rawCode A)) := (enlarged_present s).complete a
  have r : RealizesOrder M s oldCode (atom 4) :=
    ⟨h,f,fun _ => l (old_legal _),fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  induction e with
  | base d => exact r.complete d
  | refl u => exact h.refl (l u)
  | left u v => exact h.left (l u) (l v)
  | right u v => exact h.right (l u) (l v)
  | pair _ _ x y => exact h.pair x y
  | trans _ _ x y => exact h.trans x y
  | variance _ _ x y => exact h.variance x y
  | dist u v w => exact h.dist (l u) (l v) (l w)
  | greatest u v => exact h.greatest u (l v)

theorem extension_complete (r : Implements H k R) {Γ m A}
    (h : Models M (extension s H)) (d : Has s R Γ m A) :
    M (typing k (pack rawCode Γ) (termTree m) (rawCode A)) := by
  simp only [extension,models_append,structural_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨basic,alph⟩,ord⟩,conv⟩,struc⟩,facts⟩,rel⟩ := h
  have t := build basic
  have l : ∀ {A}, Legal s A → M (legal (rawCode A)) := (enlarged_present s).complete alph
  induction d with
  | var e a => exact t.var (t.lookup rawCode e) (l a)
  | lam a _ f => exact t.lam (l a) f
  | app _ _ f g => exact t.app f g
  | both _ _ f g => exact t.both f g
  | sub _ e f => exact subsume ord f (ext_order alph struc facts e)
  | any u => exact universal ord u
  | conv _ e a f => exact changeType conv f (r.complete rel e) (l a)

theorem extension_build (s H) : Build (Prov (extension s H)) := by
  have h := Prov.model (extension s H)
  unfold extension at h
  simp only [models_append] at h
  exact build h.1.1.1.1.1.1

theorem ext_candidate (s : Sys) (r : Implements H k R) (c : Recognition.Curry.Conversion R) (A m) :
    candidate (extension s H) k (rawCode A) m ↔ ∃ n, Recognition.Extended.attempt s c A n = some m := by
  rw [Recognition.Extended.attempts_iff]
  constructor
  · intro d
    have e : Rules.Scoped 0 m ∧ Has s (r.rel k) [] m (read (rawCode A)) :=
      candidate_sound (extension_sound s r) d
    rwa [read_raw,r.atInput] at e
  · rintro ⟨sc,d⟩
    exact ⟨(extension_build s H).closed sc,extension_complete r (Prov.model _) d⟩

theorem extension_iff (s : Sys) (r : Implements H k R) (A : Ty) :
    Prov (extension s H) (goal k (rawCode A)) ↔ Inhab s R A := by
  constructor
  · intro d
    have e : Inhab s (r.rel k) (read (rawCode A)) := Prov.sound (extension_sound s r) d
    rwa [read_raw,r.atInput] at e
  · rintro ⟨m,sc,d⟩
    have t := extension_build s H
    exact t.finish (t.closed sc) (extension_complete r (Prov.model _) d)

end FrontierResearch.Compiler
