import FrontierResearch.Tarski.Unfold

universe u
namespace FrontierResearch.Tarski.Net
open Boolean
variable {n k : Nat} (N : Net n)

/- A point follows live children forever. Empty children are allowed.
   The point and algebra carrier can be placed in any universe. -/
def alive (i : N.I) (p : Nat → Bool) : Nat → Prop
  | 0 => pos n (N.tag i) = true
  | j+1 => alive (N.child i (p 0)) (fun k => p (k+1)) j

structure Point (i : N.I) : Type u where
  bit : Nat → Bool
  live : ∀ j, N.alive i bit j

variable {N} {i : N.I}
theorem active (i : N.I) :
    pos n (N.tag i) = true ↔ ∃ b, pos n (N.tag (N.child i b)) = true := by
  rw [← N.plus_eq i,pos_plus,Bool.or_eq_true]
  constructor
  · rintro (a|a)
    · exact ⟨false,a⟩
    · exact ⟨true,a⟩
  · rintro ⟨b,a⟩
    cases b
    · exact Or.inl a
    · exact Or.inr a

theorem point_eq {p q : N.Point.{u} i} (e : p.bit = q.bit) : p = q := by
  cases p; cases q; cases e; rfl

def cons (b : Bool) (p : N.Point.{u} (N.child i b)) : N.Point.{u} i where
  bit := fun | 0 => b | j+1 => p.bit j
  live := fun | 0 => (active (N := N) i).mpr ⟨b,p.live 0⟩ | j+1 => p.live j

theorem exists_point (h : pos n (N.tag i) = true) : Nonempty (N.Point.{u} i) := by
  let A := {j : N.I // pos n (N.tag j) = true}
  have go (s : A) := (active (N := N) _).mp s.property
  let next (s : A) : A := ⟨_,(go s).choose_spec⟩
  let bits : Nat → A → Bool := Nat.rec (fun s => (go s).choose) (fun _ f s => f (next s))
  have live (d : Nat) (s : A) : N.alive s.val (fun j => bits j s) d := by
    induction d generalizing s with
    | zero => exact s.property
    | succ d ih => exact ih (next s)
  exact ⟨⟨_,fun j => live j ⟨i,h⟩⟩⟩

abbrev Test (N : Net n) (i : N.I) := N.Point.{u} i → Prop

def pull (A : N.Test.{u} i) (b : Bool) : N.Test.{u} (N.child i b) :=
  fun p => A (cons b p)

def paste (L : N.Test.{u} (N.child i false)) (R : N.Test.{u} (N.child i true)) : N.Test.{u} i :=
  fun p =>
    let side : (b : Bool) → N.Test.{u} (N.child i b) := fun | false => L | true => R
    side (p.bit 0) ⟨fun j => p.bit (j+1),fun j => p.live (j+1)⟩

/-- A finite observation, together with its profile. -/
inductive Event (N : Net n) : {i : N.I} → N.Test.{u} i → P n → Prop where
  | none (i : N.I) : Event N (i := i) (fun _ => False) (empty n)
  | all (i : N.I) : Event N (i := i) (fun _ => True) (N.tag i)
  | fork {i : N.I} {A : N.Test.{u} i} {x y : P n} :
      Event N (pull A false) x → Event N (pull A true) y → Event N A (plus n x y)

variable {A D : N.Test.{u} i} {x y : P n}

theorem Event.restrict (h : N.Event A x) (b : Bool) : ∃ a, N.Event (pull A b) a := by
  cases h with
  | none => exact ⟨_,.none _⟩
  | all => exact ⟨_,.all _⟩
  | fork l r => cases b; exact ⟨_,l⟩; exact ⟨_,r⟩

theorem Event.zero (h : N.Event A x) (e : ∀ p, ¬ A p) : x = empty n := by
  induction h with
  | none => rfl
  | all i =>
    apply N.dead
    cases q : pos n (N.tag i) with
    | false => rfl
    | true => exact False.elim (e (Classical.choice (exists_point (N := N) q)) True.intro)
  | fork _ _ l r =>
    rw [l (fun p => e (cons false p)),r (fun p => e (cons true p)),plus_empty]

theorem Event.top (h : N.Event A x) (e : ∀ p, A p) : x = N.tag i := by
  induction h with
  | all => rfl
  | none i =>
    symm
    apply N.dead
    cases q : pos n (N.tag i) with
    | false => rfl
    | true => exact False.elim (e (Classical.choice (exists_point (N := N) q)))
  | fork _ _ l r =>
    rw [l (fun p => e (cons false p)),r (fun p => e (cons true p)),N.plus_eq]

theorem Event.unique (h : N.Event A x) (g : N.Event A y) : x = y := by
  induction h generalizing y with
  | none => exact (g.zero fun _ => id).symm
  | all => exact (g.top fun _ => True.intro).symm
  | fork a b l r =>
    cases g with
    | none => exact (Event.fork a b).zero (fun _ => id)
    | all => exact (Event.fork a b).top (fun _ => True.intro)
    | fork c d => rw [l c,r d]

theorem Event.pos_iff (h : N.Event A x) : pos n x = true ↔ ∃ p, A p := by
  constructor
  · intro s
    apply Classical.byContradiction
    intro g
    rw [h.zero (fun p t => g ⟨p,t⟩),pos_empty] at s
    contradiction
  · rintro ⟨p,q⟩
    induction h with
    | none => contradiction
    | all => exact p.live 0
    | @fork i A x y _ _ l r =>
      let z : N.Point.{u} (N.child i (p.bit 0)) :=
        ⟨fun j => p.bit (j+1),fun j => p.live (j+1)⟩
      have f : cons (p.bit 0) z = p := by
        have bit : (cons (p.bit 0) z).bit = p.bit := by funext j; cases j <;> rfl
        exact point_eq bit
      have e : pull A (p.bit 0) z := by unfold pull; rwa [f]
      rw [pos_plus,Bool.or_eq_true]
      have h (b : Bool) (w : N.Point.{u} (N.child i b)) (s : pull A b w) :
          pos n x = true ∨ pos n y = true := by
        cases b
        · exact Or.inl (l w s)
        · exact Or.inr (r w s)
      exact h _ z e

theorem Event.neg (h : N.Event A x) : ∃ y, N.Event (fun p => ¬ A p) y := by
  induction h with
  | none => simpa using (show ∃ y, N.Event (i := _) (fun _ : N.Point.{u} _ => True) y from ⟨_,.all _⟩)
  | all => simpa using (show ∃ y, N.Event (i := _) (fun _ : N.Point.{u} _ => False) y from ⟨_,.none _⟩)
  | fork _ _ l r => exact ⟨_,.fork l.choose_spec r.choose_spec⟩

theorem Event.inter (h : N.Event A x) (e : N.Event D y) :
    ∃ z, N.Event (fun p => A p ∧ D p) z := by
  induction h generalizing y with
  | none i => simpa using (show ∃ z, N.Event (i := i) (fun _ : N.Point.{u} i => False) z from ⟨_,.none i⟩)
  | all => simpa using (show ∃ z, N.Event D z from ⟨_,e⟩)
  | fork _ _ l r =>
    exact ⟨_,.fork (l (e.restrict false).choose_spec).choose_spec
      (r (e.restrict true).choose_spec).choose_spec⟩

theorem Event.union (h : N.Event A x) (e : N.Event D y) :
    ∃ z, N.Event (fun p => A p ∨ D p) z := by
  classical
  have u := (h.neg.choose_spec.inter e.neg.choose_spec).choose_spec.neg
  have rule (a b : Prop) : (¬ (¬a ∧ ¬b)) = (a ∨ b) := by by_cases e : a <;> simp [e]
  simpa only [rule] using u

theorem Event.cut (h : N.Event A x) :
    ∃ y, N.Cut i x y ∧ N.Event (fun p => ¬ A p) y := by
  induction h with
  | none i => exact ⟨_,.right i,by simp;exact .all i⟩
  | all i => exact ⟨_,.left i,by simp;exact .none i⟩
  | fork _ _ l r =>
    obtain ⟨a,b,c⟩ := l
    obtain ⟨d,e,f⟩ := r
    exact ⟨_,.fork b e,.fork c f⟩

theorem Cut.event (h : N.Cut i x y) :
    ∃ A : N.Test.{u} i, N.Event A x ∧ N.Event (fun p => ¬ A p) y := by
  induction h with
  | left i => exact ⟨fun _ => True,.all i,by simp;exact .none i⟩
  | right i => exact ⟨fun _ => False,.none i,by simp;exact .all i⟩
  | fork _ _ l r =>
    obtain ⟨A,h,g⟩ := l
    obtain ⟨D,e,f⟩ := r
    exact ⟨paste A D,.fork h e,.fork g f⟩

def Allowed (e : k+1 ≤ n) (s a b : P n) :=
  allows (view (k+1) n e s) (view k n (Nat.le_of_succ_le e) a) (view k n (Nat.le_of_succ_le e) b)

theorem Allowed.sum {e : k+1 ≤ n} {s a b t c d : P n}
    (l : Allowed e s a b) (r : Allowed e t c d) :
    Allowed e (plus n s t) (plus n a c) (plus n b d) := by
  unfold Allowed
  rw [view_plus,view_plus,view_plus,plus_iff]
  exact ⟨_,_,_,_,l,r,rfl,rfl⟩

theorem Cut.allowed (h : N.Cut i x y) (e : k+1 ≤ n) : Allowed e (N.tag i) x y := by
  induction h with
  | left i =>
    unfold Allowed
    rw [view_empty,← prev_view e]
    exact (N.trivial i ⟨k,e⟩).1
  | right i =>
    unfold Allowed
    rw [view_empty,← prev_view e]
    exact (N.trivial i ⟨k,e⟩).2
  | fork _ _ l r => rw [← N.plus_eq]; exact l.sum r

/-- No additional split can appear when the partition is refined. -/
theorem Event.sound (h : N.Event A x) (g : N.Event D y) (e : k+1 ≤ n) :
    ∃ a b, N.Event (fun p => A p ∧ D p) a ∧ N.Event (fun p => A p ∧ ¬ D p) b ∧
      Allowed e x a b := by
  induction h generalizing y with
  | none i =>
    refine ⟨empty n,empty n,by simp;exact .none i,by simp;exact .none i,?_⟩
    simp [Allowed,empty_iff]
  | all i =>
    obtain ⟨b,s,t⟩ := g.cut
    exact ⟨_,_,by simpa using g,by simpa using t,s.allowed e⟩
  | fork _ _ l r =>
    obtain ⟨_,_,a,b,c⟩ := l (g.restrict false).choose_spec
    obtain ⟨_,_,d,f,v⟩ := r (g.restrict true).choose_spec
    exact ⟨_,_,.fork a d,.fork b f,c.sum v⟩

theorem Event.complete (h : N.Event A x) (f : N.Full) (g : Request n) (e : g.Asked x) :
    ∃ D : N.Test.{u} i, ∃ a b z, N.Event D z ∧ N.Event (fun p => A p ∧ D p) a ∧
      N.Event (fun p => A p ∧ ¬ D p) b ∧ g.Fits a b := by
  induction h generalizing g with
  | none i =>
    exact ⟨fun _ => False,_,_,_,.none i,by simp;exact .none i,by simp;exact .none i,g.fits_empty e⟩
  | all i =>
    obtain ⟨a,b,c,t⟩ := f i g e
    obtain ⟨D,p,q⟩ := Cut.event.{u} c
    exact ⟨D,a,b,a,p,by simpa using p,by simpa using q,t⟩
  | @fork i A x y _ _ l r =>
    obtain ⟨j,k,p⟩ := g.send x y
    obtain ⟨a,b,c⟩ := p e
    obtain ⟨L,_,_,_,jL,d,m,o⟩ := l _ a
    obtain ⟨R,_,_,_,jR,w,q,t⟩ := r _ b
    exact ⟨paste L R,_,_,_,.fork jL jR,.fork d w,.fork m q,c _ _ _ _ o t⟩

variable (N) (i)
abbrev Carrier := {A : N.Test.{u} i // ∃ x, N.Event A x}

abbrev algebra : BA.{u} where
  El := N.Carrier.{u} i
  zero := ⟨fun _ => False,_,.none i⟩
  one := ⟨fun _ => True,_,.all i⟩
  inf a b := ⟨fun p => a.val p ∧ b.val p,a.property.choose_spec.inter b.property.choose_spec⟩
  sup a b := ⟨fun p => a.val p ∨ b.val p,a.property.choose_spec.union b.property.choose_spec⟩
  compl a := ⟨fun p => ¬ a.val p,a.property.choose_spec.neg⟩
  inf_comm _ _ := Subtype.ext (funext fun _ => propext and_comm)
  sup_comm _ _ := Subtype.ext (funext fun _ => propext or_comm)
  inf_dist _ _ _ := Subtype.ext (funext fun _ => propext and_or_left)
  sup_dist _ _ _ := Subtype.ext (funext fun _ => propext or_and_left)
  inf_one _ := Subtype.ext (funext fun _ => and_true _)
  sup_zero _ := Subtype.ext (funext fun _ => or_false _)
  inf_compl _ := Subtype.ext (funext fun _ => propext ⟨fun h => h.2 h.1,False.elim⟩)
  sup_compl _ := Subtype.ext (funext fun _ => propext (iff_true_intro (Classical.em _)))

theorem view_zero (x : P n) : view 0 n (Nat.zero_le _) x = pos n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [view_step (Nat.zero_le n)];exact ih (prev x)

/-- The actual observations in the path algebra agree at each depth
    with the advertised profile. -/
theorem correct (f : N.Full) (e : k ≤ n) (A : N.Carrier.{u} i) (x : P n)
    (h : N.Event A.val x) : mark (N.algebra.{u} i) k A = view k n e x := by
  induction k generalizing A x with
  | zero =>
    rw [view_zero]
    apply Bool.eq_iff_iff.mpr
    have r : pos 0 (mark (N.algebra.{u} i) 0 A) = true ↔ A ≠ (N.algebra.{u} i).zero :=
      pos_mark _
    refine r.trans (Iff.trans ?_ h.pos_iff.symm)
    constructor
    · intro nz
      apply Classical.byContradiction
      intro t
      exact nz (Subtype.ext (funext fun p => propext ⟨fun y => t ⟨p,y⟩,False.elim⟩))
    · rintro ⟨p,hp⟩ rfl
      exact hp
  | succ k ih =>
    have le := Nat.le_of_succ_le e
    apply Tarski.ext
    · rw [prev_view]
      exact ih le A x h
    intro a b
    rw [mark_iff]
    constructor
    · rintro ⟨D,rfl,rfl⟩
      change N.Carrier.{u} i at D
      obtain ⟨v,w,p,q,t⟩ := h.sound D.property.choose_spec e
      have l := ih le ⟨_,v,p⟩ v p
      have r := ih le ⟨_,w,q⟩ w q
      rw [l,r]
      exact t
    · intro ok
      let g : Request n := ⟨⟨k,e⟩,a,b⟩
      obtain ⟨D,v,w,z,d,p,q,t⟩ := h.complete f g ok
      exact ⟨⟨D,z,d⟩,(ih le ⟨_,v,p⟩ v p).trans t.1,(ih le ⟨_,w,q⟩ w q).trans t.2⟩

end FrontierResearch.Tarski.Net

namespace FrontierResearch.Tarski
open Boolean

theorem realizes {n} {s : P n} (a : possible s = true) :
    ∃ B : BA.{u}, mark B n B.one = s := by
  obtain ⟨S,h,g⟩ := (possible_iff s).mp a
  let N := Schedule.net h
  let v : N.I := (⟨s,g⟩,[])
  refine ⟨N.algebra.{u} v,?_⟩
  have r := N.correct.{u} v (Schedule.full h) (Nat.le_refl n)
    (N.algebra.{u} v).one _ (.all v)
  rw [view_self] at r
  exact r

theorem spectrum {n} (s : P n) :
    possible s = true ↔ ∃ B : BA.{u}, mark B n B.one = s :=
  ⟨realizes,by rintro ⟨B,rfl⟩; exact mark_possible B B.one⟩

end FrontierResearch.Tarski
