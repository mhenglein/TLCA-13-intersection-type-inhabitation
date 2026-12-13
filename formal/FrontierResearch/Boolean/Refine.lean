import FrontierResearch.Boolean.Limit

universe u
namespace FrontierResearch.Boolean

/-- A finite partition of 1 without empty regions. A coloring of the
    regions may still leave any number of *labels* empty. -/
structure Frame (B : BA.{u}) where
  rows : Rows
  cell : rows.I → B.El
  part : B.Part cell
  nz : ∀ r, cell r ≠ B.zero

namespace Frame
variable {B : BA.{u}} {n m : Nat} {M N O : Frame B}
abbrev I (M : Frame B) := M.rows.I

def root (h : B.zero ≠ B.one) : Frame B where
  rows := ⟨Fin 1,0,List.finRange 1,List.mem_finRange⟩
  cell := fun _ => B.one
  part := B.top_part
  nz := fun _ => Ne.symm h

def Projects (M N : Frame B) (f : N.I → M.I) :=
  ∀ r, B.Le (N.cell r) (M.cell (f r))

def Describes (M : Frame B) (c : M.I → Fin n) (x : Fin n → B.El) :=
  B.Part x ∧ ∀ r, B.Le (M.cell r) (x (c r))

theorem Projects.pull {f : N.I → M.I} {c : M.I → Fin n} {x : Fin n → B.El}
    (h : M.Projects N f) (a : M.Describes c x) : N.Describes (c ∘ f) x :=
  ⟨a.1,fun r => (h r).trans (a.2 _)⟩

def colors (M : Frame B) (c : M.I → Fin n) (i : Fin n) :=
  B.union (M.rows.all.filter fun r => c r = i) M.cell

theorem hit_colors (M : Frame B) (c : M.I → Fin n) (i : Fin n) (u : B.El) :
    B.Hit u (M.colors c i) ↔ ∃ r, c r = i ∧ B.Hit u (M.cell r) :=
  BA.group M.rows.all M.rows.covers (fun r => c r = i)

theorem colored (M : Frame B) (c : M.I → Fin n) : M.Describes c (M.colors c) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro u h
    obtain ⟨r,a⟩ := M.part.1 _ h
    exact ⟨c r,(M.hit_colors ..).mpr ⟨r,rfl,a⟩⟩
  · intro i j h
    obtain ⟨s,rfl,a⟩ := (M.hit_colors ..).mp h
    obtain ⟨r,rfl,b⟩ := (M.hit_colors ..).mp a.symm
    exact congrArg c (M.part.2 _ _ b.symm)
  · intro r
    exact BA.le_of_hits fun u h => (M.hit_colors ..).mpr ⟨r,rfl,h⟩

variable {c : M.I → Fin n} {x : Fin n → B.El} {y : Fin m → B.El}

/-- A nonempty intersection contains part of a row, so both labels
    must occur on that row. -/
theorem Describes.labels {d : M.I → Fin m} (a : M.Describes c x)
    (b : M.Describes d y) {i j} (h : B.Hit (x i) (y j)) :
    ∃ r, c r = i ∧ d r = j := by
  obtain ⟨r,g⟩ := M.part.1 _ h
  exact ⟨r,a.1.2 _ _ (((g.symm.up (B.le_first ..)).symm.up (a.2 r)).symm),
    b.1.2 _ _ (((g.symm.up (B.le_last ..)).symm.up (b.2 r)).symm)⟩

theorem Describes.unique {z : Fin n → B.El} (a : M.Describes c x)
    (b : M.Describes c z) : x = z := by
  have le {u v : Fin n → B.El} (h : M.Describes c u) (k : M.Describes c v) (i) :
      B.Le (u i) (v i) := by
    apply k.1.subcell
    intro j e
    obtain ⟨_,p,q⟩ := h.labels k e
    exact p.symm.trans q
  exact funext fun i => (le a b i).antisymm (le b a i)

theorem compatible {p : List Nat} {f : N.I → M.I} {d : N.I → Fin p.length}
    {z : Fin p.length → B.El} (h : M.Projects N f) (a : M.Describes c x)
    (b : N.Describes d z) :
    B.Split p x z ↔ ∀ r, p.get (d r) = (c (f r)).val := by
  have g := h.pull a
  constructor
  · intro s r
    exact s.2 (c (f r)) (d r) (((g.2 r).both (b.2 r)).nonzero (N.nz r))
  · intro t
    refine ⟨b.1,?_⟩
    intro i j e
    obtain ⟨r,rfl,rfl⟩ := g.labels b e
    exact t r

private theorem small_where {α : Type} (s : Small α) (P : α → Prop) :
    Small {a // P a} := by
  classical
  obtain ⟨l,h⟩ := s
  let keep := l.filter P
  let sub (a : {a // a ∈ keep}) : {a // P a} :=
    ⟨a.val,of_decide_eq_true (List.mem_filter.mp a.property).2⟩
  refine ⟨keep.attach.map sub,?_⟩
  rintro ⟨a,p⟩
  have g : a ∈ keep := by simp [keep,h,p]
  exact List.mem_map.mpr ⟨⟨a,g⟩,List.mem_attach ..,rfl⟩

/-- Cut each old row by each new part, retaining exactly the nonzero
    intersections. No choice of atoms of the algebra is needed. -/
theorem refineBy (M : Frame B) (a : B.Part y) :
    ∃ N : Frame B, ∃ f, M.Projects N f ∧ ∃ d, N.Describes d y := by
  let pair := M.I × Fin m
  let nonzero (z : pair) := B.Hit (M.cell z.1) (y z.2)
  let J := {z // nonzero z}
  have finite : Small pair := by
    refine ⟨M.rows.all.flatMap fun r => (List.finRange m).map (r, ·),?_⟩
    rintro ⟨r,i⟩
    exact List.mem_flatMap.mpr ⟨r,M.rows.covers r,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩
  obtain ⟨i,hit⟩ := a.1 _ (M.nz M.rows.point)
  let rows := Rows.ofSmall (small_where finite nonzero) ⟨(M.rows.point,i),hit⟩
  let u (r : J) := B.inf (M.cell r.val.1) (y r.val.2)
  have part : B.Part u := by
    constructor
    · intro z nz
      obtain ⟨r,hr⟩ := M.part.1 _ nz
      obtain ⟨j,g⟩ := a.1 _ hr
      refine ⟨⟨(r,j),(g.symm.up (B.le_last ..)).symm⟩,?_⟩
      have l := B.le_first (B.inf z (M.cell r)) (y j)
      exact ((l.trans (B.le_first ..)).both
        ((l.trans (B.le_last ..)).both (B.le_last ..))).nonzero g
    · intro r s h
      exact Subtype.ext (Prod.ext
        (M.part.2 _ _ (((h.up (B.le_first ..)).symm.up (B.le_first ..)).symm))
        (a.2 _ _ (((h.up (B.le_last ..)).symm.up (B.le_last ..)).symm)))
  exact ⟨⟨rows,u,part,fun r => r.property⟩,fun r => r.val.1,fun _ => B.le_first ..,
    fun r => r.val.2,a,fun _ => B.le_last ..⟩

/-- A request tests one subformula at one coloring. -/
structure Request (B : BA.{u}) where
  arity : Nat
  input : Fin arity → B.El
  test : Formula

/-- It suffices to exhibit *one* witness when a split fails. -/
def Answer (N : Frame B) (x : Fin n → B.El) : Formula → Prop
  | .yes => True
  | .split p w k => (Formula.split p w k).eval B x ∨
      ∃ y, B.Split p x y ∧ (∀ i, (k i).eval B y) ∧ ∃ d, N.Describes d y

def Answers (N : Frame B) (t : Request B) := N.Answer t.input t.test

theorem Answers.keep {f : O.I → N.I} {t : Request B} (h : N.Answers t)
    (u : N.Projects O f) : O.Answers t := by
  rcases t with ⟨n,x,_|⟨p,w,k⟩⟩
  · trivial
  · rcases h with s | ⟨y,a,b,d,c⟩
    · exact Or.inl s
    · exact Or.inr ⟨y,a,b,_,u.pull c⟩

theorem answer (M : Frame B) (t : Request B) :
    ∃ N : Frame B, ∃ f, M.Projects N f ∧ N.Answers t := by
  rcases t with ⟨n,x,_|⟨p,w,k⟩⟩
  · exact ⟨M,id,fun _ => B.le_refl _,True.intro⟩
  · by_cases s : (Formula.split p w k).eval B x
    · exact ⟨M,id,fun _ => B.le_refl _,Or.inl s⟩
    · change ¬∀ y, B.Split p x y → ¬∀ i, (k i).eval B y at s
      obtain ⟨y,h⟩ := Classical.not_forall.mp s
      obtain ⟨a,b⟩ := Classical.not_imp.mp h
      obtain ⟨N,f,u,d,c⟩ := M.refineBy a.1
      exact ⟨N,f,u,Or.inr ⟨y,a,Classical.byContradiction b,d,c⟩⟩

theorem batch (M : Frame B) (ts : List (Request B)) :
    ∃ N : Frame B, ∃ f, M.Projects N f ∧ ∀ t ∈ ts, N.Answers t := by
  induction ts generalizing M with
  | nil => exact ⟨M,id,fun _ => B.le_refl _,by simp⟩
  | cons t ts ih =>
    obtain ⟨N,f,u,h⟩ := M.answer t
    obtain ⟨O,g,v,k⟩ := ih N
    refine ⟨O,f ∘ g,fun r => (v r).trans (u _),?_⟩
    intro a e
    rcases List.mem_cons.mp e with rfl | b
    · exact h.keep v
    · exact k _ b

theorem colorings (M : Frame B) (n : Nat) : Small (M.I → Fin n) :=
  small_fun ⟨M.rows.all,M.rows.covers⟩ (fun _ => small_fin n)

noncomputable def menu (M : Frame B) (q : Formula) (n : Nat) :=
  (M.colorings n).choose.map (fun c => Request.mk n (M.colors c) q)

noncomputable def tasks (M : Frame B) : Formula → Nat → List (Request B)
  | .yes, _ => []
  | .split p w k, n => M.menu (.split p w k) n ++
      (List.finRange w).flatMap fun i => M.tasks (k i) p.length

theorem listed (p : List Nat) {w : Nat} (k : Fin w → Formula) (c : M.I → Fin n) :
    Request.mk n (M.colors c) (.split p w k) ∈ M.tasks (.split p w k) n :=
  List.mem_append_left _ (List.mem_map.mpr ⟨c,(M.colorings n).choose_spec _,rfl⟩)

theorem subtask {p : List Nat} {w : Nat} {k : Fin w → Formula}
    {t : Request B} {i : Fin w} (a : t ∈ M.tasks (k i) p.length) :
    t ∈ M.tasks (.split p w k) n :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,a⟩)

end Frame

end FrontierResearch.Boolean
