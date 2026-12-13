import FrontierResearch.Compiler.TableRows

namespace FrontierResearch.Compiler
namespace Tables
open Computability Recursive.Syntax Regular
open Recognition.Curry (read read_raw)
open Recognition.RecursiveRegular
variable {b : Nat} {M : Model} {d : Table b}

open Pat in
def layers : Theory :=
  let ps := var 0
  let a := var 1
  let c := var 2
  let x := var 3
  let y := var 4
  let sub := [P.member ps a x, P.member ps c y]
  [⟨Q.layer ps (node leaf a) (node leaf a),[]⟩,
   ⟨Q.layer ps (P.arr a c) (P.arr x y),sub⟩,
   ⟨Q.layer ps (P.meet a c) (P.meet x y),sub⟩]

theorem layers_sound (h : ∀ n x, M (aux n x) ↔ extra d n x) : Models M layers := by
  simp only [layers,models_cons,models_nil,and_true,Valid,Require]
  exact ⟨fun _ => (h 4 _).mpr (Layer.leaf _),
    fun _ e f => (h 4 _).mpr (Layer.arr ((h 0 _).mp e) ((h 0 _).mp f)),
    fun _ e f => (h 4 _).mpr (Layer.meet ((h 0 _).mp e) ((h 0 _).mp f))⟩

theorem layer_intro {ps : Pairs} {a c} (mem : Models M membership) (l : Models M layers)
    (u : Layer (related ps) a c) :
    M (aux 4 (triple (equationsHeader ps) (rawCode a) (rawCode c))) := by
  simp only [layers,models_cons,models_nil,and_true,Valid,Require] at l
  let k := equationsHeader ps
  cases u with
  | leaf i => exact l.1 (bind [k,numeral i])
  | @arr a x c y e f =>
    exact l.2.1 (bind [k,rawCode a,rawCode c,rawCode x,rawCode y])
      (member_intro mem e) (member_intro mem f)
  | @meet a x c y e f =>
    exact l.2.2 (bind [k,rawCode a,rawCode c,rawCode x,rawCode y])
      (member_intro mem e) (member_intro mem f)

open Pat in
def certificates : Theory :=
  let k := var 0
  let ps := var 1
  let xs := var 2
  let a := var 3
  let c := var 4
  let x := var 5
  let y := var 6
  [⟨Q.good k ps leaf,[]⟩,
   ⟨Q.good k ps (node (node a c) xs),
    [Q.view k a x,Q.view k c y,Q.layer ps x y,Q.good k ps xs]⟩,
   ⟨P.convert k a c,[P.member ps a c,Q.good k ps ps]⟩]

theorem check_cons {k ps xs a c x y} (u : viewOk d k a x) (v : viewOk d k c y)
    (l : layerOk ps x y) (r : checked d k ps xs) : checked d k ps (.node (.node a c) xs) := by
  intro eq m n e
  change (m,n) ∈ (read a,read c) :: pairs xs at e
  rcases List.mem_cons.mp e with h | h
  · cases h
    unfold layerOk at l
    rwa [u eq,v eq] at l
  · exact r eq m n h

def rel (d : Table b) (k : Tree) (a c : Ty) := k = key d → TreeEq d a c

theorem certify {k ps a c} (e : inPairs (triple ps a c))
    (u : checked d k ps ps) : rel d k (read a) (read c) :=
  fun eq => ⟨related (pairs ps),u eq,e⟩

theorem cert_sound (h : ∀ n x, M (aux n x) ↔ extra d n x)
    (f : ∀ k a c, rel d k (read a) (read c) → M (convert k a c)) :
    Models M certificates := by
  simp only [certificates,models_cons,models_nil,and_true,Valid,Require]
  refine ⟨?_,?_,?_⟩
  · exact fun _ => (h 5 _).mpr (fun _ _ _ e => List.not_mem_nil e |>.elim)
  · exact fun _ u v l r => (h 5 _).mpr (check_cons ((h 3 _).mp u) ((h 3 _).mp v)
      ((h 4 _).mp l) ((h 5 _).mp r))
  · exact fun v e u => f (v 0) (v 3) (v 4) (certify (ps := v 1) ((h 0 _).mp e) ((h 5 _).mp u))

def rules := membership ++ lookupRules ++ views ++ layers ++ certificates

theorem certify_complete (h : Models M rules) {ps : Pairs} (u : Bisim d (related ps))
    {a c} (e : (a,c) ∈ ps) : M (convert (key d) (rawCode a) (rawCode c)) := by
  simp only [rules,models_append] at h
  obtain ⟨⟨⟨⟨mem,look⟩,view⟩,layer⟩,cert⟩ := h
  simp only [certificates,models_cons,models_nil,and_true,Valid,Require] at cert
  let j := equationsHeader ps
  suffices ∀ xs : Pairs, xs ⊆ ps → M (aux 5 (triple (key d) j (equationsHeader xs))) by
    exact cert.2.2 (bind [key d,j,.leaf,rawCode a,rawCode c]) (member_intro mem e)
      (this ps (fun _ v => v))
  intro xs
  induction xs with
  | nil => exact fun _ => cert.1 (bind [key d,j])
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    intro sub
    have root := u x y (sub (List.mem_cons_self ..))
    exact cert.2.1 (bind [key d,j,equationsHeader xs,rawCode x,rawCode y,
        rawCode (expose d x),rawCode (expose d y)])
      (view_intro d look view x) (view_intro d look view y)
      (layer_intro mem layer root) (ih fun _ v => sub (List.mem_cons_of_mem _ v))

/-- The existing terminating comparison supplies a finite bisimulation.
    The emitted rules need only verify one, for the table in the input. -/
def unfolding (d : Table b) : Implements rules (key d) (TreeEq d) where
  rel := rel d
  extra := extra d
  atInput := by funext a c; exact propext ⟨fun f => f rfl,fun e _ => e⟩
  sound := by
    intro p o t
    let S : Meaning Ty := ⟨read,p,o,rel d,t,extra d⟩
    have h (n x) : S.interpret (aux n x) ↔ extra d n x := by
      simp only [Meaning.interpret,aux,tag,fst,snd,Recognition.index_numeral]
      rfl
    simp only [rules,models_append]
    exact ⟨⟨⟨⟨membership_sound (h 0),lookup_sound h⟩,views_sound h⟩,layers_sound h⟩,
      cert_sound h (fun _ _ _ e => e)⟩
  complete := by
    intro M h a c e
    have g := (equal_iff d a c).mpr e
    let ps := initial (nodes d a c)
    exact certify_complete h (stable d ps.length ps (Nat.le_refl _)) (of_decide_eq_true g)

end Tables

end FrontierResearch.Compiler
