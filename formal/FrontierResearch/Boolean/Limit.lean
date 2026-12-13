import FrontierResearch.Boolean.Algebra

universe u
namespace FrontierResearch.Boolean.Tower
variable (L : Tower) {i j k : Nat}

/-- A live row occurs in every later image. No onto hypothesis. -/
def Live (r : L.Row i) := ∀ j (h : i ≤ j), ∃ t, L.back h t = r

theorem live_back (h : i ≤ j) {r : L.Row j} (v : L.Live r) : L.Live (L.back h r) := by
  intro k e
  obtain ⟨s,p⟩ := v (max j k) (Nat.le_max_left ..)
  exact ⟨L.back (Nat.le_max_right ..) s,by rw [L.comp,← p,L.comp]⟩

/-- All rows at a sufficiently late stage project to live rows of stage i. -/
theorem eventual (i : Nat) : ∃ j, ∃ h : i ≤ j, ∀ t, L.Live (L.back h t) := by
  have bound (r : L.Row i) : ∃ j, ∃ h : i ≤ j, ∀ t, L.back h t = r → L.Live r := by
    by_cases e : L.Live r
    · exact ⟨i,Nat.le_refl _,fun _ _ => e⟩
    unfold Live at e
    obtain ⟨j,p⟩ := Classical.not_forall.mp e
    obtain ⟨h,u⟩ := Classical.not_forall.mp p
    exact ⟨j,h,fun t k => False.elim (u ⟨t,k⟩)⟩
  obtain ⟨f,p⟩ := Classical.axiomOfChoice bound
  let j := (L.rows i).bound f
  have le (r : L.Row i) : f r ≤ j := (L.rows i).le_bound _ _
  let x := (L.rows i).point
  have e : i ≤ j := Nat.le_trans (p x).choose (le x)
  refine ⟨j,e,?_⟩
  intro t
  obtain ⟨h,u⟩ := p (L.back e t)
  exact u (L.back (le _) t) (L.comp ..)

theorem successor (r : L.Row i) (v : L.Live r) :
    ∃ s : L.Row (i+1), L.Live s ∧ L.back (Nat.le_succ i) s = r := by
  obtain ⟨j,h,d⟩ := L.eventual (i+1)
  obtain ⟨t,e⟩ := v j (Nat.le_trans (Nat.le_succ i) h)
  exact ⟨_,d t,(L.comp ..).trans e⟩

structure Thread : Type u where
  row : ∀ i, L.Row i
  agree : ∀ {i j} (e : i ≤ j), L.back e (row j) = row i

theorem through (x : L.Row i) (v : L.Live x) :
    ∃ t : L.Thread.{u}, t.row i = x := by
  let go : (n : Nat) → {r : L.Row n // L.Live r} := Nat.rec
    ⟨_,L.live_back (Nat.zero_le i) v⟩
    (fun n r => if h : n+1 ≤ i then ⟨_,L.live_back h v⟩
      else ⟨_,(L.successor _ r.property).choose_spec.1⟩)
  have early (n : Nat) (h : n ≤ i) : (go n).val = L.back h x := by
    cases n with
    | zero => rfl
    | succ n => simp only [go,dif_pos h]
  have step (n : Nat) : L.back (Nat.le_succ n) (go (n+1)).val = (go n).val := by
    by_cases h : n+1 ≤ i
    · rw [early _ h,L.comp,early n (by omega)]
    · simp only [go,dif_neg h]
      exact (L.successor _ (go n).property).choose_spec.2
  have chain {j k} (e : j ≤ k) : L.back e (go k).val = (go j).val := by
    induction e with
    | refl => exact L.same ..
    | @step n h ih => rw [← L.comp h (Nat.le_succ n),step,ih]
  exact ⟨⟨fun n => (go n).val,chain⟩,(early i (Nat.le_refl i)).trans (L.same ..)⟩

theorem populated : Nonempty L.Thread.{u} := by
  obtain ⟨j,e,h⟩ := L.eventual 0
  exact ⟨(L.through.{u} _ (h (L.rows j).point)).choose⟩

/-- Cylinder sets. Membership depends on a single finite coordinate. -/
def AtStage (x : L.Thread.{u} → Prop) (i : Nat) :=
  ∀ t u : L.Thread.{u}, t.row i = u.row i → (x t ↔ x u)

theorem later {x} (p : L.AtStage x i) (h : i ≤ j) : L.AtStage x j := by
  intro t u e
  apply p
  rw [← t.agree h,← u.agree h,e]

abbrev Piece := {x : L.Thread.{u} → Prop // ∃ i, L.AtStage x i}

def combine (op : Prop → Prop → Prop) (a b : L.Piece.{u}) : L.Piece.{u} :=
  ⟨fun t => op (a.val t) (b.val t), by
    obtain ⟨i,f⟩ := a.property
    obtain ⟨j,g⟩ := b.property
    refine ⟨max i j,?_⟩
    intro t u h
    change op (a.val t) (b.val t) ↔ op (a.val u) (b.val u)
    rw [L.later f (Nat.le_max_left ..) t u h,L.later g (Nat.le_max_right ..) t u h]⟩

def complement (a : L.Piece.{u}) : L.Piece.{u} :=
  ⟨fun t => ¬ a.val t, by
    obtain ⟨i,f⟩ := a.property
    exact ⟨i,fun t u h => not_congr (f t u h)⟩⟩

def algebra : BA.{u} where
  El := L.Piece.{u}
  zero := ⟨fun _ => False,0,fun _ _ _ => Iff.rfl⟩
  one := ⟨fun _ => True,0,fun _ _ _ => Iff.rfl⟩
  inf := L.combine And
  sup := L.combine Or
  compl := L.complement
  inf_comm _ _ := Subtype.ext (funext fun _ => propext and_comm)
  sup_comm _ _ := Subtype.ext (funext fun _ => propext or_comm)
  inf_dist _ _ _ := Subtype.ext (funext fun _ => propext and_or_left)
  sup_dist _ _ _ := Subtype.ext (funext fun _ => propext or_and_left)
  inf_one _ := Subtype.ext (funext fun _ => and_true _)
  sup_zero _ := Subtype.ext (funext fun _ => or_false _)
  inf_compl _ := Subtype.ext (funext fun _ => propext ⟨fun h => h.2 h.1,False.elim⟩)
  sup_compl _ := Subtype.ext (funext fun _ => propext (iff_true_intro (Classical.em _)))

theorem nonzero (a : L.Piece.{u}) : a ≠ L.algebra.{u}.zero ↔ ∃ t, a.val t := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro e
    exact h (Subtype.ext (funext fun t => propext
      ⟨fun f => e ⟨t,f⟩, fun k => False.elim k⟩))
  · rintro ⟨t,h⟩ rfl
    exact h

theorem nontrivial : L.algebra.{u}.zero ≠ L.algebra.{u}.one := by
  obtain ⟨t⟩ := L.populated.{u}
  exact Ne.symm ((L.nonzero _).mpr ⟨t,True.intro⟩)

theorem overlap (a b : L.Piece.{u}) : L.algebra.{u}.Hit a b ↔ ∃ t, a.val t ∧ b.val t :=
  L.nonzero (L.combine And a b)

def cylinder (p : L.Row i → Prop) : L.Piece.{u} :=
  ⟨fun t => p (t.row i), i, fun _ _ e => iff_of_eq (congrArg p e)⟩

/-- Moving to a common stage kills exactly the transient differences. -/
theorem same_set (p : L.Row i → Prop) (q : L.Row j → Prop) :
    L.cylinder.{u} p = L.cylinder.{u} q ↔
    ∃ k, ∃ h : i ≤ k, ∃ e : j ≤ k, ∀ r, p (L.back h r) ↔ q (L.back e r) := by
  constructor
  · intro eq
    obtain ⟨k,h,g⟩ := L.eventual (max i j)
    have a := Nat.le_max_left i j
    have b := Nat.le_max_right i j
    refine ⟨k,Nat.le_trans a h,Nat.le_trans b h,?_⟩
    intro r
    obtain ⟨t,u⟩ := L.through.{u} _ (g r)
    rw [← L.comp a h,← L.comp b h,← u,t.agree a,t.agree b]
    exact iff_of_eq (congrArg (fun X : L.Piece.{u} => X.val t) eq)
  · rintro ⟨k,h,e,v⟩
    apply Subtype.ext
    funext t
    change p (t.row i) = q (t.row j)
    exact propext (by simpa only [t.agree] using v (t.row k))

/-- The natural numbers chosen in a successful lookup are bounded even
    when the parent list has repeated entries or no entries. -/
theorem split_test {n w : Nat} (p : List Nat) (f : Fin w → Formula)
    (c : L.Row i → Fin n) :
    (Formula.split p w f).Holds L (i := i) (fun r => (c r).val) ↔
    ∀ j (h : i ≤ j) (d : L.Row j → Fin p.length),
      (∀ r, p.get (d r) = (c (L.back h r)).val) →
      ¬ ∀ k, (f k).Holds L (i := j) (fun r => (d r).val) := by
  rw [Formula.Holds]
  constructor
  · intro v j h d e
    apply v j h (fun r => (d r).val)
    intro r
    rw [List.getElem?_eq_getElem (d r).isLt]
    exact congrArg some (e r)
  · intro v j h d e
    have a (r) := List.getElem?_eq_some_iff.mp (e r)
    exact v j h (fun r => ⟨d r,(a r).choose⟩) (fun r => (a r).choose_spec)

variable {n : Nat}

/-- The colour of a thread at this stage names its unique piece. -/
def Describes (c : L.Row i → Fin n) (x : Fin n → L.Piece.{u}) :=
  ∀ (t : L.Thread.{u}) (k : Fin n), (x k).val t ↔ c (t.row i) = k

def cells (c : L.Row i → Fin n) (k : Fin n) : L.Piece.{u} :=
  L.cylinder.{u} (fun r => c r = k)

theorem cells_part (c : L.Row i → Fin n) : L.algebra.{u}.Part (L.cells.{u} c) := by
  constructor
  · intro a h
    obtain ⟨t,e⟩ := (L.nonzero _).mp h
    exact ⟨c (t.row i),(L.overlap ..).mpr ⟨t,e,rfl⟩⟩
  · intro u v h
    obtain ⟨t,p,q⟩ := (L.overlap ..).mp h
    exact Eq.trans (Eq.symm (show c (t.row i) = u from p)) q

theorem split_cells {p : List Nat} {c : L.Row i → Fin n} {x : Fin n → L.Piece.{u}}
    (a : L.Describes c x) (h : i ≤ j) (d : L.Row j → Fin p.length)
    (e : ∀ r, p.get (d r) = (c (L.back h r)).val) :
    L.algebra.{u}.Split p x (L.cells.{u} d) := by
  refine ⟨L.cells_part d,?_⟩
  intro u v hit
  obtain ⟨t,b,g⟩ := (L.overlap ..).mp hit
  rw [← (a t u).mp b,← (show d (t.row j) = v from g),e,t.agree]

theorem common_stage (x : Fin n → L.Piece.{u}) :
    ∃ j, ∀ k, L.AtStage (x k).val j := by
  obtain ⟨b,v⟩ := Classical.axiomOfChoice (fun k => (x k).property)
  let stage := ((List.finRange n).map b).foldr max 0
  refine ⟨stage,?_⟩
  intro k
  apply L.later (v k)
  have m : b k ∈ (List.finRange n).map b := List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩
  unfold stage
  generalize (List.finRange n).map b = l at *
  induction l with
  | nil => cases m
  | cons a l ih =>
    rcases List.mem_cons.mp m with e|e
    · rw [e]; exact Nat.le_max_left ..
    · exact Nat.le_trans (ih e) (Nat.le_max_right ..)

theorem covers {x : Fin n → L.Piece.{u}} (part : L.algebra.{u}.Part x) (t : L.Thread.{u}) :
    ∃ k, (x k).val t := by
  obtain ⟨i,d⟩ := L.common_stage x
  let region := L.cylinder.{u} (fun r => r = t.row i)
  have ne : region ≠ L.algebra.{u}.zero := (L.nonzero _).mpr ⟨t,rfl⟩
  obtain ⟨k,u⟩ := part.1 _ ne
  obtain ⟨s,h,a⟩ := (L.overlap ..).mp u
  exact ⟨k,(d k s t h).mp a⟩

/-- Realize an arbitrary Boolean split simultaneously. Some rows of the
    starting stage may have no descendant. Only the later rows need labels. -/
theorem realize {p : List Nat} {c : L.Row i → Fin n} {x : Fin n → L.Piece.{u}}
    {y : Fin p.length → L.Piece.{u}} (a : L.Describes c x) (s : L.algebra.{u}.Split p x y) :
    ∃ k, ∃ h : i ≤ k, ∃ d : L.Row k → Fin p.length,
      (∀ r, p.get (d r) = (c (L.back h r)).val) ∧ L.Describes d y := by
  obtain ⟨j,f⟩ := L.common_stage y
  obtain ⟨k,e,g⟩ := L.eventual (max i j)
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice (fun r => L.through.{u} _ (g r))
  obtain ⟨d,hd⟩ := Classical.axiomOfChoice (fun r => L.covers s.1 (u r))
  have li := Nat.le_max_left i j
  refine ⟨k,Nat.le_trans li e,d,?_,?_⟩
  · intro r
    apply s.2
    apply (L.overlap ..).mpr
    refine ⟨u r,(a ..).mpr ?_,hd r⟩
    rw [← (u r).agree li,hu,L.comp]
  · intro t m
    have eq : (u (t.row k)).row (max i j) = t.row (max i j) :=
      (hu _).trans (t.agree e)
    have hit := (L.later (f (d (t.row k))) (Nat.le_max_right ..) _ _ eq).mp (hd (t.row k))
    constructor
    · intro b
      exact s.1.2 _ _ ((L.overlap ..).mpr ⟨t,hit,b⟩)
    · intro b
      rw [← b]
      exact hit

theorem comparison (q : Formula) (c : L.Row i → Fin n) (x : Fin n → L.Piece.{u})
    (a : L.Describes c x) :
    q.Holds L (i := i) (fun r => (c r).val) ↔ q.eval L.algebra.{u} x := by
  induction q generalizing n i with
  | yes => rfl
  | split p w f ih =>
    rw [L.split_test]
    change _ ↔ ∀ y : Fin p.length → L.Piece.{u}, L.algebra.{u}.Split p x y →
      ¬∀ k, (f k).eval L.algebra.{u} y
    constructor
    · intro v y s b
      obtain ⟨k,h,d,e,g⟩ := L.realize a s
      exact v k h d e (fun u => (ih u d y g).mpr (b u))
    · intro v j h d e b
      exact v (L.cells.{u} d) (L.split_cells a h d e)
        (fun u => (ih u d _ (fun _ _ => Iff.rfl)).mp (b u))

theorem at_root (q : Formula) :
    q.Holds L (i := 0) (fun _ => 0) ↔ q.eval L.algebra.{u} (n := 1) (fun _ => L.algebra.{u}.one) :=
  L.comparison q (i := 0) (n := 1) (fun _ => 0) _
    (fun _ k => iff_of_true True.intro (Fin.ext (by omega)))

theorem of_algebras {q : Formula} (h : q.AlgebraValid.{u}) : q.Valid :=
  fun M => (M.at_root q).mpr (h _ M.nontrivial)

end FrontierResearch.Boolean.Tower
