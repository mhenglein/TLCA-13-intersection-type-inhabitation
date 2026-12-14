import FrontierResearch.Family.Graph
import FrontierResearch.Family.Paths

/-! The syntax and the Ω-free shape of the output, independent of the
    proofs about typing, saturation and graph representation. -/
namespace FrontierResearch.Family
open Rules Sys Ty
variable {s : Sys}

def bits : Ops Bool := ⟨(· && ·),(· || ·),(· = true)⟩

def Form.depth : Form → Nat
  | .test _ => 0
  | .gate _ A B => max A.depth B.depth + 1

def Form.ty (z : Kit s) (ρ : Nat → Bool) : Form → Ty s
  | .test e => if e.val bits ρ then w else phi z.p
  | .gate b A B =>
    let f := fun i => arr (A.ty z (env b ρ i)) (arr (B.ty z (env b ρ i)) w)
    meet (f true) (f false)

def target (z : Kit s) (A : Form) := arr (A.ty z (fun _ => false)) w

/-- Only this finite syntactic map is run on an input. -/
def problem {s : Sys} (z : Kit s) (A : Dyad 0) := target z A.counter

variable (z : Kit s)

theorem Form.rank_le (A : Form) (ρ : Nat → Bool) : rank (A.ty z ρ) ≤ A.depth := by
  induction A generalizing ρ with
  | test e => rw [Form.ty]; split <;> exact Nat.le_refl _
  | gate b A B ha hb =>
    have left (σ) := Nat.succ_le_succ (Nat.le_trans (ha σ) (Nat.le_max_left _ B.depth))
    have right (σ) := Nat.succ_le_succ (Nat.le_trans (hb σ) (Nat.le_max_right A.depth _))
    simp only [Form.ty,rank,Form.depth,Nat.max_le,left,right,Nat.zero_le,and_self]

theorem rank_target (A : Form) : rank (target z A) ≤ A.depth + 1 :=
  Nat.max_le.mpr ⟨Nat.succ_le_succ (A.rank_le z _),Nat.zero_le _⟩

/-- Every non-atomic test is a choice between two pairs of premises. -/
inductive Shape : Ty s → Prop where
  | low : Shape .w
  | high (p : s ≠ Sc) : Shape (.phi p)
  | choice : Shape B → Shape C → Shape D → Shape E →
      Shape (.meet (.arr B (.arr C .w)) (.arr D (.arr E .w)))

theorem image (B : Form) (ρ : Nat → Bool) : Shape (B.ty z ρ) := by
  induction B generalizing ρ with
  | test e =>
    rw [Form.ty]; split
    · exact .low
    · exact .high z.p
  | gate b B C f g =>
    exact .choice (f _) (g _) (f _) (g _)

theorem restricted (B : Dyad 0) : ∃ C, problem z B = .arr C .w ∧ Shape C :=
  ⟨_,rfl,image z B.counter _⟩

end FrontierResearch.Family
