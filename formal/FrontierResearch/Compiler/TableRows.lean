import FrontierResearch.Compiler.Conversion

namespace FrontierResearch.Compiler
namespace Tables
open Computability Recursive.Syntax Regular
open Recognition (index index_numeral)
open Recognition.Curry (read read_raw)
open Recognition.RecursiveRegular (related)
variable {b : Nat} {M : Model} {d : Table b}

def triple (x y z : Tree) := Tree.node x (.node y z)
def key (d : Table b) := tableHeader ⟨b,d⟩
def prefixRows (d : Table b) (n : Nat) := Tree.node (numeral n) (rows d.body n)

/-- A lookup only makes a claim when the header is an actual prefix of
    the table. Rows are stored in decreasing index order. -/
def rowOk (d : Table b) (k i y : Tree) :=
  ∀ n, k = prefixRows d n → index i < n ∧ read y = d.body (index i)

def viewOk (d : Table b) (k x y : Tree) :=
  k = key d → read y = expose d (read x)

def layerOk (ps x y : Tree) := Layer (related (pairs ps)) (read x) (read y)

def checked (d : Table b) (k ps xs : Tree) :=
  k = key d → ∀ a c, (a,c) ∈ pairs xs →
    Layer (related (pairs ps)) (expose d a) (expose d c)

def extra (d : Table b) : Nat → Tree → Prop
  | 0, x => inPairs x
  | 1, x => index (fst x) ≤ index (snd x)
  | 2, x => rowOk d (fst x) (fst (snd x)) (snd (snd x))
  | 3, x => viewOk d (fst x) (fst (snd x)) (snd (snd x))
  | 4, x => layerOk (fst x) (fst (snd x)) (snd (snd x))
  | 5, x => checked d (fst x) (fst (snd x)) (snd (snd x))
  | _, _ => False

namespace Q
open Pat
def le (a i : Pat) := P.aux 1 (node a i)
def row (k i y : Pat) := P.aux 2 (node k (node i y))
def view (k x y : Pat) := P.aux 3 (node k (node x y))
def layer (ps x y : Pat) := P.aux 4 (node ps (node x y))
def good (k ps xs : Pat) := P.aux 5 (node k (node ps xs))
end Q

open Pat in
def lookupRules : Theory :=
  let n := var 0
  let i := var 1
  let y := var 2
  let rs := var 3
  let succ := node leaf
  [⟨Q.le leaf i,[]⟩,
   ⟨Q.le (succ n) (succ i),[Q.le n i]⟩,
   ⟨Q.row (node (succ n) (node y rs)) n y,[]⟩,
   ⟨Q.row (node (succ n) (node (var 4) rs)) i y,[Q.row (node n rs) i y]⟩]

theorem top_row (n y rs : Tree) :
    rowOk d (.node (.node .leaf n) (.node y rs)) n y := by
  intro j e
  cases j with
  | zero => cases e
  | succ j =>
    simp only [prefixRows,numeral,rows,Tree.node.injEq] at e
    rcases e with ⟨⟨_,rfl⟩,rfl,rfl⟩
    simp

theorem next_row {n rs i y z : Tree} (h : rowOk d (.node n rs) i y) :
    rowOk d (.node (.node .leaf n) (.node z rs)) i y := by
  intro j e
  cases j with
  | zero => cases e
  | succ j =>
    simp only [prefixRows,numeral,rows,Tree.node.injEq] at e
    have u := h j (by rw [e.1.2,e.2.2]; rfl)
    exact ⟨Nat.lt_succ_of_lt u.1,u.2⟩

theorem lookup_sound (h : ∀ n x, M (aux n x) ↔ extra d n x) : Models M lookupRules := by
  simp only [lookupRules,models_cons,models_nil,and_true,Valid,Require]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun v => (h 1 _).mpr (Nat.zero_le (index (v 1)))
  · exact fun _ e => (h 1 _).mpr (Nat.succ_le_succ ((h 1 _).mp e))
  · exact fun v => (h 2 _).mpr (top_row (v 0) (v 2) (v 3))
  · exact fun _ e => (h 2 _).mpr (next_row ((h 2 _).mp e))

theorem le_intro (h : Models M lookupRules) {i n} (u : n ≤ i) :
    M (aux 1 (.node (numeral n) (numeral i))) := by
  simp only [lookupRules,models_cons,models_nil,and_true,Valid,Require] at h
  induction n generalizing i with
  | zero => exact h.1 (bind [.leaf,numeral i])
  | succ n ih =>
    cases i with
    | zero => contradiction
    | succ i => exact h.2.1 (bind [numeral n,numeral i]) (ih (Nat.le_of_succ_le_succ u))

theorem row_intro (d : Table b) (h : Models M lookupRules) {i n} (u : i < n) :
    M (aux 2 (triple (prefixRows d n) (numeral i) (rawCode (d.body i)))) := by
  simp only [lookupRules,models_cons,models_nil,and_true,Valid,Require] at h
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases e : i = n
    · subst i
      exact h.2.2.1 (bind [numeral n,.leaf,rawCode (d.body n),rows d.body n])
    · exact h.2.2.2 (bind [numeral n,numeral i,rawCode (d.body i),rows d.body n,
        rawCode (d.body n)]) (ih (by omega))

open Pat in
def views : Theory :=
  let a := var 0
  let c := var 1
  let k := var 2
  let h := node a k
  let t := node leaf c
  [⟨Q.view k (P.arr a c) (P.arr a c),[]⟩,
   ⟨Q.view k (P.meet a c) (P.meet a c),[]⟩,
   ⟨Q.view k t a,[Q.row k c a]⟩,
   ⟨Q.view h t t,[Q.le a c]⟩]

theorem view_row {k i a} (h : rowOk d k i a) : viewOk d k (.node .leaf i) a := by
  intro e
  have u := h b e
  change read a = expose d (.atom (index i))
  rw [expose,if_pos u.1,u.2]

theorem view_late {n i rs} (h : index n ≤ index i) :
    viewOk d (.node n rs) (.node .leaf i) (.node .leaf i) := by
  intro e
  have eq : n = numeral b := (Tree.node.inj e).1
  rw [eq,index_numeral] at h
  change Ty.atom (index i) = expose d (.atom (index i))
  rw [expose,if_neg (Nat.not_lt.mpr h)]

theorem views_sound (h : ∀ n x, M (aux n x) ↔ extra d n x) : Models M views := by
  simp only [views,models_cons,models_nil,and_true,Valid,Require]
  exact ⟨fun _ => (h 3 _).mpr (fun _ => rfl),fun _ => (h 3 _).mpr (fun _ => rfl),
    fun _ e => (h 3 _).mpr (view_row ((h 2 _).mp e)),
    fun _ e => (h 3 _).mpr (view_late ((h 1 _).mp e))⟩

theorem view_intro (d : Table b) (h : Models M lookupRules) (v : Models M views) (a) :
    M (aux 3 (triple (key d) (rawCode a) (rawCode (expose d a)))) := by
  simp only [views,models_cons,models_nil,and_true,Valid,Require] at v
  cases a with
  | arr a c => exact v.1 (bind [rawCode a,rawCode c,key d])
  | meet a c => exact v.2.1 (bind [rawCode a,rawCode c,key d])
  | atom i =>
    rw [expose]
    split
    next lt => exact v.2.2.1 (bind [rawCode (d.body i),numeral i,key d]) (row_intro d h lt)
    next ge => exact v.2.2.2 (bind [numeral b,numeral i,rows d.body b]) (le_intro h (Nat.le_of_not_lt ge))

end Tables

end FrontierResearch.Compiler
