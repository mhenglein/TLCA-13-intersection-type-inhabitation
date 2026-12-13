import FrontierResearch.Computability.Language

namespace FrontierResearch.Computability.Horn
open Family.Closure NatDyad

variable {V : Type} {R : V → V → Prop} {t : Tags V}
abbrev Values (R : V → V → Prop) (t : Tags V) := {v // R v (t 0)}

/-- A choice of witnesses in a possibly nondeterministic graph. -/
structure Selection (R : V → V → Prop) (t : Tags V) where
  tip : Values R t
  tip_ok : R tip.val (t 1)
  loop : ∀ v : Values R t, R v.val v.val
  br : Values R t → Values R t → Values R t
  br_ok : ∀ a b, Link R t a.val b.val (br a b).val

theorem select_values (b : Base R t) : Nonempty (Selection R t) := by
  obtain ⟨⟨l,v,k⟩,r,q⟩ := b
  have supply (a b : Values R t) : ∃ z : Values R t, Link R t a.val b.val z.val := by
    obtain ⟨z,m,h⟩ := q a b a.property b.property
    exact ⟨⟨z,m⟩,h⟩
  exact ⟨⟨⟨l,v⟩,k,fun z => r z z.property,fun a b => Classical.choose (supply a b),
    fun a b => Classical.choose_spec (supply a b)⟩⟩

namespace Selection
variable (s : Selection R t)

def model : Model (Values R t) where
  tip := s.tip
  br := s.br
  acc z := R z.val (t 4)

theorem represents (σ : Fin 8 → Values R t) (p : Pat) :
    Rep R t (fun i => (σ i).val) p (val s.model σ p).val := by
  induction p with
  | var i => exact ⟨(σ i).property,s.loop (σ i)⟩
  | tip => exact ⟨s.tip.property,s.tip_ok⟩
  | br p q a b =>
    exact ⟨(s.br _ _).property,_,_,s.br_ok (val s.model σ p) (val s.model σ q),a,b⟩

theorem ground_rep (σ : Fin 8 → V) (x : Tree) :
    Rep R t σ (ground x) (fold s.model x).val := by
  induction x with
  | leaf => exact ⟨s.tip.property,s.tip_ok⟩
  | node x y a b =>
    exact ⟨(s.br _ _).property,_,_,s.br_ok (fold s.model x) (fold s.model y),a,b⟩

theorem models {r} (h : Clause R t r) : Holds s.model r := by
  intro σ pre
  refine h (fun i => (σ i).val) (fun i => (σ i).property) ?_ _ (s.represents σ _)
  exact fun p e => ⟨_,s.represents σ p,pre p e⟩

end Selection

theorem valid_of_run (x : Tree) (d : D x) : (formula x).Valid := by
  intro V R ρ
  by_cases h : ∀ z, R z z
  · intro _
    exact h
  apply (formula_iff h ρ x).mpr
  rintro ⟨b,c⟩ σ
  obtain ⟨s⟩ := select_values b
  exact ⟨_,s.ground_rep σ _,sound s.model (fun r e => s.models (c r e)) x d⟩

end FrontierResearch.Computability.Horn
