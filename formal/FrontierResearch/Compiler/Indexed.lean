import FrontierResearch.Compiler.Order

namespace FrontierResearch.Compiler
open Computability
open Recognition (Mode Typing termTree readTerm read_term)
open Rules (Sys Universal Ty Scoped)
variable {s : Sys} {M : Model}

def allTypes : Theory := [⟨P.legal (.var 0),[]⟩]

theorem every_legal (h : Models M allTypes) (a) : M (legal a) := by
  simp only [allTypes,models_cons,models_nil,and_true,Valid,Require] at h
  exact h (bind [a])

/-- Arbitrary bit trees are allowed inside certificates. Unavailable letters
    decode to w. This does not enlarge the type alphabet for any system. -/
def restore (s : Sys) : Recursive.Syntax.Ty → Ty s
  | .atom 1 => if p : s ≠ .Sc then .phi p else .w
  | .atom 2 => if u : Universal s then .top u else .w
  | .atom _ => .w
  | .arr A B => .arr (restore s A) (restore s B)
  | .meet A B => .meet (restore s A) (restore s B)

def decode (s : Sys) (a : Tree) := restore s (Recognition.Curry.read a)

@[simp] theorem decode_ty (A : Ty s) : decode s (tyCode A) = A := by
  induction A with
  | w => rfl
  | phi p => change (if q : s ≠ .Sc then Ty.phi q else .w) = _; rw [dif_pos p]
  | top u => change (if q : Universal s then Ty.top q else .w) = _; rw [dif_pos u]
  | arr a b l r => change Ty.arr (decode s (tyCode a)) (decode s (tyCode b)) = _; rw [l,r]
  | meet a b l r => change Ty.meet (decode s (tyCode a)) (decode s (tyCode b)) = _; rw [l,r]

def sense (s : Sys) (k : Mode) : Meaning (Ty s) where
  read := decode s
  allowed := fun _ => True
  order := Rules.Sub
  conversion := fun _ _ _ => False
  has := fun _ => Typing k

def indexed (s : Sys) (k : Mode) : Theory :=
  common ++ allTypes ++ match k with
    | .bare => projections
    | .full => ordered s (atom 2) ++ structuralRules s (atom 2) ++ constants s tyCode

theorem indexed_sound (s : Sys) (k : Mode) :
    Models (sense s k).interpret (indexed s k) := by
  simp only [indexed,models_append]
  refine ⟨⟨common_sound _ ?_,?_⟩,?_⟩
  · cases k
    · exact ⟨fun e _ => Rules.Has.var e, fun _ => Rules.Has.lam, Rules.Has.app, Rules.Has.both⟩
    · exact ⟨fun e _ => Family.Bare.var e, fun _ => Family.Bare.lam,
        Family.Bare.app, Family.Bare.both⟩
  · simp only [allTypes,models_cons,models_nil,and_true,Valid,Require]
    exact fun _ => True.intro
  · cases k with
    | bare => exact projections_sound _ fun _ _ d => ⟨Family.Bare.left d, Family.Bare.right d⟩
    | full =>
      have top (u : Universal s) : decode s (atom 2) = .top u := decode_ty (.top u)
      simp only [models_append,structural_iff]
      refine ⟨⟨ordered_sound _ _ _ Rules.Has.sub ?_,?_⟩,constants_sound _ ?_⟩
      · intro _ Γ m u
        change Rules.Has Γ m (decode s (atom 2))
        rw [top u]
        exact .any u
      · refine ⟨fun _ => Rules.Sub.refl,fun _ _ => Rules.Sub.left,fun _ _ => Rules.Sub.right,
          fun f g => Rules.Sub.trans f g,fun f g => Rules.Sub.pair f g,
          fun f g => Rules.Sub.variance f g,fun _ _ _ => Rules.Sub.dist,?_⟩
        intro a u _
        change Rules.Sub (decode s a) (decode s (atom 2))
        rw [top u]
        exact .greatest u
      · intro a b h
        change Rules.Sub (decode s (tyCode a)) (decode s (tyCode b))
        rwa [decode_ty,decode_ty]

theorem indexed_complete (k : Mode) {Γ m} {A : Ty s} (h : Models M (indexed s k))
    (d : Typing k Γ m A) : M (typing .leaf (pack tyCode Γ) (termTree m) (tyCode A)) := by
  simp only [indexed,models_append] at h
  have t := build h.1.1
  have l := every_legal h.1.2
  cases k with
  | bare =>
    change Family.Bare Γ m A at d
    have p : Models M projections := h.2
    induction d with
    | var e => exact t.var (t.lookup tyCode e) (l _)
    | lam _ f => exact t.lam (l _) f
    | app _ _ f g => exact t.app f g
    | both _ _ f g => exact t.both f g
    | left _ f => exact (project p f).1
    | right _ f => exact (project p f).2
  | full =>
    change Rules.Has Γ m A at d
    simp only [models_append,structural_iff] at h
    have r : RealizesOrder M s tyCode (atom 2) :=
      ⟨h.2.1.2,h.2.2,fun _ => l _,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
    induction d with
    | var e => exact t.var (t.lookup tyCode e) (l _)
    | lam _ f => exact t.lam (l _) f
    | app _ _ f g => exact t.app f g
    | both _ _ f g => exact t.both f g
    | sub _ e f => exact subsume h.2.1.1 f (r.complete e)
    | any u => exact universal h.2.1.1 u

/-- The compilation preserves even the set of candidate witnesses, before
    existentially hiding the witness in the accepting state. -/
def candidate (L : Theory) (k a : Tree) (m : Rules.Tm) :=
  Prov L (scope .leaf (termTree m)) ∧ Prov L (typing k .leaf (termTree m) a)

theorem candidate_sound {α} {S : Meaning α} {L k a m}
    (h : Models S.interpret L) (d : candidate L k a m) :
    Scoped 0 m ∧ S.has k [] m (S.read a) := by
  have sc : Scoped 0 (readTerm (termTree m)) := Prov.sound h d.1
  have ty : S.has k [] (readTerm (termTree m)) (S.read a) := Prov.sound h d.2
  rw [read_term] at sc ty
  exact ⟨sc,ty⟩

theorem indexed_candidate (k : Mode) (A : Ty s) (m : Rules.Tm) :
    candidate (indexed s k) .leaf (tyCode A) m ↔ ∃ n, Recognition.attempt k A n = some m := by
  rw [Recognition.attempts_iff]
  constructor
  · intro d
    have e : Scoped 0 m ∧ Typing k [] m (decode s (tyCode A)) :=
      candidate_sound (indexed_sound s k) d
    rwa [decode_ty] at e
  · rintro ⟨sc,ty⟩
    have h := Prov.model (indexed s k)
    have g := h
    unfold indexed at g
    have t := build (models_append.mp (models_append.mp g).1).1
    exact ⟨t.closed sc,indexed_complete k h ty⟩

theorem indexed_iff (k : Mode) (A : Ty s) :
    Prov (indexed s k) (goal .leaf (tyCode A)) ↔ ∃ m, Recognition.search k A = some m := by
  rw [Recognition.search,Recognition.firstHit_iff]
  constructor
  · intro d
    have e : ∃ m, Scoped 0 m ∧ Typing k [] m (decode s (tyCode A)) :=
      Prov.sound (indexed_sound s k) d
    rw [decode_ty] at e
    obtain ⟨m,h⟩ := e
    obtain ⟨n,f⟩ := (Recognition.attempts_iff k A m).mpr h
    exact ⟨n,m,f⟩
  · rintro ⟨n,m,f⟩
    have d := (indexed_candidate k A m).mpr ⟨n,f⟩
    have h := Prov.model (indexed s k)
    unfold indexed at h
    exact (build (models_append.mp (models_append.mp h).1).1).finish d.1 d.2

end FrontierResearch.Compiler
