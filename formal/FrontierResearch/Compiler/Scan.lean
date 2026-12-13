import FrontierResearch.Compiler.BackendProof
import FrontierResearch.Compiler.Time

namespace FrontierResearch.Compiler
open Computability
namespace Backend
variable {p : Code} {q r e z o : Nat} {ls xs ys : List Nat}

theorem zero_ok (p : Code) : 0 < (device p).symbols := by
  change 0 < 2 * largest p + 4
  omega

theorem pc_mem (h : q ∈ pcs p) : Phase.ctl q ∈ (device p).states := by
  simp [device,states,h]

theorem back_mem (h : q ∈ pcs p) : Phase.back q ∈ (device p).states := by
  simp [device,states,h]

theorem clean_tail {x} (g : Clean p (x :: xs)) :
    (0 < x ∧ x < symbols p) ∧ Clean p xs := List.forall_mem_cons.mp g

def cfg (p : Code) (q : Phase) (t : Tape) := (device p).cfg (some q) t
def home (p : Code) (q : Nat) (xs : List Nat) := cfg p (.ctl q) ⟨[],0,xs⟩

def rightOf (ls xs : List Nat) : Tape := ⟨ls ++ [0],xs.headD 0,xs.tail⟩

theorem rewind (hq : q ∈ pcs p) (g : Clean p ls) {y : Nat} (ys : List Nat) :
    Leads (machine p) (cfg p (.back q) (moveLeft 0 ⟨ls ++ [0],y,ys⟩))
      (home p q (ls.reverse ++ y :: ys)) := by
  induction ls generalizing y ys with
  | nil =>
    exact (device p).tick (t := ⟨[],0,y :: ys⟩) (r := some (.ctl q))
      (y := 0) (dir := .stay) (back_mem hq) (zero_ok p) rfl
  | cons x ls ih =>
    obtain ⟨⟨pos,bound⟩,tail⟩ := clean_tail g
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    have a : (device p).δ (.back q) x = keep (.back q) x .left := by
      simp [device,action,Nat.ne_of_gt pos]
    exact ((device p).tick (t := ⟨ls ++ [0],x,y :: ys⟩) (back_mem hq) bound a).trans
      (ih tail (y := x) (y :: ys))

/-- When the head first crosses the end of a finite log, one explicit
    blank may remain on the right. This never becomes a stack entry. -/
def pad (b : Bool) : List Nat := if b then [0] else []

def tailPad (b : Bool) (v : Option Bool) : List Nat := pad (b || v.isNone)

theorem scan {v b} (h : Pop r xs v ys) (g : Clean p xs) (l : Clean p ls)
    (mem : Phase.scan r e z o ∈ (device p).states) (dest : branch e z o v ∈ pcs p) :
    Leads (machine p) (cfg p (.scan r e z o) (rightOf ls (xs ++ pad b)))
      (home p (branch e z o v) (ls.reverse ++ (ys ++ tailPad b v))) := by
  induction h generalizing ls with
  | miss =>
    have a := (device p).tick (t := ⟨ls ++ [0],0,[]⟩) (r := some (.back e))
      (y := 0) (dir := .left) mem (zero_ok p) rfl
    have u := a.trans (rewind dest l [])
    cases b <;> exact u
  | @hit bit xs =>
    have bnd := (clean_tail g).1.2
    have step : (device p).δ (.scan r e z o) (event r bit) =
        keep (.back (branch e z o (some bit))) hole .left := by
      have nz := Nat.ne_of_gt (clean_tail g).1.1
      have ne : event r true ≠ event r false := by
        intro eq
        have k := live_event r r true
        rw [eq,live_event] at k
        simp at k
      cases bit <;> simp [device,action,branch,ne,nz]
    have a := (device p).tick (t := ⟨ls ++ [0],event r bit,xs ++ pad b⟩) mem bnd step
    rw [show tailPad b (some bit) = pad b by simp [tailPad]]
    exact a.trans (rewind dest l (xs ++ pad b))
  | @skip v x xs ys no _ ih =>
    obtain ⟨⟨pos,bnd⟩,tail⟩ := clean_tail g
    have nf (bit : Bool) : x ≠ event r bit := by
      intro eq
      rw [eq,live_event] at no
      simp at no
    have step : (device p).δ (.scan r e z o) x = keep (.scan r e z o) x .right := by
      simp [device,action,Nat.ne_of_gt pos,nf]
    have a := (device p).tick (t := ⟨ls ++ [0],x,xs ++ pad b⟩) mem bnd step
    have c : Clean p (x :: ls) := List.forall_mem_cons.mpr ⟨⟨pos,bnd⟩,l⟩
    have u := ih tail c dest
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at u
    have eq : applyMove 0 .right ⟨ls ++ [0],x,xs ++ pad b⟩ =
        rightOf (x::ls) (xs ++ pad b) := by
      cases xs ++ pad b <;> rfl
    exact a.trans (eq.symm ▸ u)

end Backend

end FrontierResearch.Compiler
