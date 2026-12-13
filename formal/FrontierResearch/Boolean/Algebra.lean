import FrontierResearch.Boolean.Sentence

namespace FrontierResearch.Boolean

/-- Huntington's eight identities, including the trivial algebra.
    See Jeřábek, Boolean algebras, Definition 1. -/
structure BA where
  El : Type
  zero : El
  one : El
  inf : El → El → El
  sup : El → El → El
  compl : El → El
  inf_comm : ∀ x y, inf x y = inf y x
  sup_comm : ∀ x y, sup x y = sup y x
  inf_dist : ∀ x y z, inf x (sup y z) = sup (inf x y) (inf x z)
  sup_dist : ∀ x y z, sup x (inf y z) = inf (sup x y) (sup x z)
  inf_one : ∀ x, inf x one = x
  sup_zero : ∀ x, sup x zero = x
  inf_compl : ∀ x, inf x (compl x) = zero
  sup_compl : ∀ x, sup x (compl x) = one

namespace BA
variable (B : BA)

def Hit (x y : B.El) := B.inf x y ≠ B.zero

/-- Cells may be zero. Coverage means no nonzero element misses them all. -/
def Part {ι : Type} (x : ι → B.El) :=
  (∀ u, u ≠ B.zero → ∃ i, B.Hit u (x i)) ∧
  ∀ i j, B.Hit (x i) (x j) → i = j

def Split {n : Nat} (p : List Nat) (x : Fin n → B.El) (y : Fin p.length → B.El) :=
  B.Part y ∧ ∀ i j, B.Hit (x i) (y j) → p.get j = i.val

end BA

/-- Interpret the existing finite test in a Boolean algebra. The number of
    current cells is explicit, even when every cell has disappeared. -/
def Formula.eval (B : BA) : Formula → {n : Nat} → (Fin n → B.El) → Prop
  | .yes, _, _ => True
  | .split p w f, _, x =>
    ∀ y : Fin p.length → B.El, B.Split p x y → ¬ ∀ k : Fin w, (f k).eval B y

def Formula.AlgebraValid (q : Formula) :=
  ∀ B : BA, B.zero ≠ B.one → q.eval B (n := 1) (fun _ => B.one)

end FrontierResearch.Boolean
