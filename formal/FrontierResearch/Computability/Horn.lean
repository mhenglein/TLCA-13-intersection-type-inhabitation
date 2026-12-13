import FrontierResearch.Computability.Programs

namespace FrontierResearch.Computability.Horn

inductive Pat where
  | var (i : Fin 8)
  | tip
  | br (a b : Pat)

structure Rule where
  pre : List Pat
  post : Pat

structure Model (V : Type) where
  tip : V
  br : V → V → V
  acc : V → Prop

variable {V : Type}

def val (m : Model V) (ρ : Fin 8 → V) : Pat → V
  | .var i => ρ i
  | .tip => m.tip
  | .br a b => m.br (val m ρ a) (val m ρ b)

def fold (m : Model V) : Tree → V
  | .leaf => m.tip
  | .node a b => m.br (fold m a) (fold m b)

def Holds (m : Model V) (r : Rule) : Prop :=
  ∀ ρ, (∀ p ∈ r.pre, m.acc (val m ρ p)) → m.acc (val m ρ r.post)

def ground : Tree → Pat
  | .leaf => .tip
  | .node a b => .br (ground a) (ground b)

def query (x : Tree) := ground (.node (.node x x) .leaf)

theorem val_ground (m : Model V) (ρ) (x) : val m ρ (ground x) = fold m x := by
  induction x <;> simp [ground,val,fold, *]

def free : Model Tree where
  tip := .leaf
  br := .node
  acc
    | .node (.node p i) o => Eval p i o
    | _ => False

theorem free_iff (x : Tree) : free.acc (.node (.node x x) .leaf) ↔ D x := Iff.rfl

open Pat
def triple (p i o : Pat) := br (br p i) o
def op (n : Nat) (a : Pat) := br (ground (numeral n)) a
def binary (n : Nat) (a b : Pat) := br (op n a) b

-- const
def r01 : Rule :=
  let v := var 0
  let i := var 1
  ⟨[],
    triple (op 0 v) i v⟩

-- ident
def r02 : Rule :=
  let i := var 0
  ⟨[],
    triple (op 1 tip) i i⟩

-- first
def r03 : Rule :=
  let a := var 0
  let b := var 1
  ⟨[],
    triple (op 2 tip) (br a b) a⟩

-- second
def r04 : Rule :=
  let a := var 0
  let b := var 1
  ⟨[],
    triple (op 3 tip) (br a b) b⟩

-- pair
def r05 : Rule :=
  let p := var 0
  let q := var 1
  let i := var 2
  let a := var 3
  let b := var 4
  ⟨[triple p i a,
    triple q i b],
    triple (binary 4 p q) i (br a b)⟩

-- compose
def r06 : Rule :=
  let p := var 0
  let q := var 1
  let i := var 2
  let a := var 3
  let b := var 4
  ⟨[triple q i a,
    triple p a b],
    triple (binary 5 p q) i b⟩

-- ifLeaf_yes
def r07 : Rule :=
  let p := var 0
  let a := var 1
  let b := var 2
  let i := var 3
  let o := var 4
  ⟨[triple p i tip,
    triple a i o],
    triple (binary 6 p (br a b)) i o⟩

-- ifLeaf_no
def r08 : Rule :=
  let p := var 0
  let a := var 1
  let b := var 2
  let i := var 3
  let c := var 4
  let d := var 5
  let o := var 6
  ⟨[triple p i (br c d),
    triple b i o],
    triple (binary 6 p (br a b)) i o⟩

-- structural_leaf
def r09 : Rule :=
  let p := var 0
  let q := var 1
  let k := var 2
  let o := var 3
  ⟨[triple p k o],
    triple (binary 7 p q) (br k tip) o⟩

-- structural_node
def r10 : Rule :=
  let p := var 0
  let q := var 1
  let k := var 2
  let a := var 3
  let b := var 4
  let u := var 5
  let v := var 6
  let o := var 7
  ⟨[triple (binary 7 p q) (br k a) u,
    triple (binary 7 p q) (br k b) v,
    triple q (br k (br u v)) o],
    triple (binary 7 p q) (br k (br a b)) o⟩

-- search_done
def r11 : Rule :=
  let p := var 0
  let i := var 1
  let o := var 2
  ⟨[triple p i (br tip o)],
    triple (op 8 p) i o⟩

-- search_more
def r12 : Rule :=
  let p := var 0
  let i := var 1
  let a := var 2
  let b := var 3
  let t := var 4
  let o := var 5
  ⟨[triple p i (br (br a b) t),
    triple (op 8 p) t o],
    triple (op 8 p) i o⟩

-- universal
def r13 : Rule :=
  let p := var 0
  let i := var 1
  let o := var 2
  ⟨[triple p i o],
    triple (op 9 tip) (br p i) o⟩

def rules : List Rule :=
  [r01,r02,r03,r04,r05,r06,r07,r08,r09,r10,r11,r12,r13]

theorem free_holds : ∀ r ∈ rules, Holds free r := by
  intro r hr
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro ρ h
    exact Eval.const ..
  · intro ρ h
    exact Eval.ident ..
  · intro ρ h
    exact Eval.first ..
  · intro ρ h
    exact Eval.second ..
  · intro ρ h
    simp [r05] at h
    exact Eval.pair h.1 h.2
  · intro ρ h
    simp [r06] at h
    exact Eval.compose h.1 h.2
  · intro ρ h
    simp [r07] at h
    exact Eval.ifLeaf_yes h.1 h.2
  · intro ρ h
    simp [r08] at h
    exact Eval.ifLeaf_no h.1 h.2
  · intro ρ h
    simp [r09] at h
    exact Eval.structural_leaf h
  · intro ρ h
    simp [r10] at h
    exact Eval.structural_node h.1 h.2.1 h.2.2
  · intro ρ h
    simp [r11] at h
    exact Eval.search_done h
  · intro ρ h
    simp [r12] at h
    exact Eval.search_more h.1 h.2
  · intro ρ h
    simp [r13] at h
    exact Eval.universal h

def slots (a b c d e f g h : V) : Fin 8 → V
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | 7 => h

theorem sound_eval (m : Model V) (h : ∀ r ∈ rules, Holds m r) {p i o : Tree}
    (e : Eval p i o) : m.acc (fold m (.node (.node p i) o)) := by
  induction e with
  | @const v i =>
    apply h r01 (by simp [rules]) (slots (fold m v) (fold m i) m.tip m.tip m.tip m.tip m.tip m.tip)
    simp [r01]
  | @ident i =>
    apply h r02 (by simp [rules]) (slots (fold m i) m.tip m.tip m.tip m.tip m.tip m.tip m.tip)
    simp [r02]
  | @first a b =>
    apply h r03 (by simp [rules]) (slots (fold m a) (fold m b) m.tip m.tip m.tip m.tip m.tip m.tip)
    simp [r03]
  | @second a b =>
    apply h r04 (by simp [rules]) (slots (fold m a) (fold m b) m.tip m.tip m.tip m.tip m.tip m.tip)
    simp [r04]
  | @pair p q i a b _ _ h0 h1 =>
    apply h r05 (by simp [rules]) (slots (fold m p) (fold m q) (fold m i) (fold m a) (fold m b) m.tip m.tip m.tip)
    simp [r05]
    exact ⟨h0,h1⟩
  | @compose p q i a b _ _ h0 h1 =>
    apply h r06 (by simp [rules]) (slots (fold m p) (fold m q) (fold m i) (fold m a) (fold m b) m.tip m.tip m.tip)
    simp [r06]
    exact ⟨h0,h1⟩
  | @ifLeaf_yes p a b i o _ _ h0 h1 =>
    apply h r07 (by simp [rules]) (slots (fold m p) (fold m a) (fold m b) (fold m i) (fold m o) m.tip m.tip m.tip)
    simp [r07]
    exact ⟨h0,h1⟩
  | @ifLeaf_no p a b i c d o _ _ h0 h1 =>
    apply h r08 (by simp [rules]) (slots (fold m p) (fold m a) (fold m b) (fold m i) (fold m c) (fold m d) (fold m o) m.tip)
    simp [r08]
    exact ⟨h0,h1⟩
  | @structural_leaf p q k o _ h0 =>
    apply h r09 (by simp [rules]) (slots (fold m p) (fold m q) (fold m k) (fold m o) m.tip m.tip m.tip m.tip)
    simp [r09]
    exact h0
  | @structural_node p q k a b u v o _ _ _ h0 h1 h2 =>
    apply h r10 (by simp [rules]) (slots (fold m p) (fold m q) (fold m k) (fold m a) (fold m b) (fold m u) (fold m v) (fold m o))
    simp [r10]
    exact ⟨h0,h1,h2⟩
  | @search_done p i o _ h0 =>
    apply h r11 (by simp [rules]) (slots (fold m p) (fold m i) (fold m o) m.tip m.tip m.tip m.tip m.tip)
    simp [r11]
    exact h0
  | @search_more p i a b t o _ _ h0 h1 =>
    apply h r12 (by simp [rules]) (slots (fold m p) (fold m i) (fold m a) (fold m b) (fold m t) (fold m o) m.tip m.tip)
    simp [r12]
    exact ⟨h0,h1⟩
  | @universal p i o _ h0 =>
    apply h r13 (by simp [rules]) (slots (fold m p) (fold m i) (fold m o) m.tip m.tip m.tip m.tip m.tip)
    simp [r13]
    exact h0

theorem sound (m : Model V) (h : ∀ r ∈ rules, Holds m r) (x : Tree) :
    D x → m.acc (fold m (.node (.node x x) .leaf)) := sound_eval m h

end FrontierResearch.Computability.Horn
