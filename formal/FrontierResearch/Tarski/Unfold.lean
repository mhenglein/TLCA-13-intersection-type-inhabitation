import FrontierResearch.Tarski.Support

namespace FrontierResearch.Tarski
variable {n : Nat}

/-- An infinite unfolding is described by its local transition map. -/
structure Net (n : Nat) where
  I : Type
  tag : I → P n
  child : I → Bool → I
  plus_eq : ∀ i, plus n (tag (child i false)) (tag (child i true)) = tag i
  dead : ∀ i, pos n (tag i) = false → tag i = empty n
  trivial : ∀ i (j : Fin n), let t := view (j.val+1) n j.isLt (tag i); allows t (prev t) (empty j.val) ∧ allows t (empty j.val) (prev t)

namespace Net
variable (N : Net n)

/-- A finite binary decision tree over the unfolding assigns each leaf to a side. -/
inductive Cut : N.I → P n → P n → Prop where
  | left (i) : Cut i (N.tag i) (empty n)
  | right (i) : Cut i (empty n) (N.tag i)
  | fork {i a b c d} : Cut (N.child i false) a b → Cut (N.child i true) c d →
      Cut i (plus n a c) (plus n b d)

def Answers (i : N.I) (g : Request n) :=
  g.Asked (N.tag i) → ∃ x y, N.Cut i x y ∧ g.Fits x y

def Full := ∀ i g, N.Answers i g

theorem extend (i : N.I) (below : ∀ b g, N.Answers (N.child i b) g) :
    ∀ g, N.Answers i g := by
  intro g h
  rw [← N.plus_eq i] at h
  obtain ⟨l,r,e⟩ := g.send (N.tag (N.child i false)) (N.tag (N.child i true))
  obtain ⟨hl,hr,t⟩ := e h
  obtain ⟨a,b,x,p⟩ := below false l hl
  obtain ⟨c,d,y,q⟩ := below true r hr
  exact ⟨_,_,.fork x y,t a b c d p q⟩

end Net

namespace Schedule
variable {S : P n → Bool}

abbrev Node (S : P n → Bool) := {x // S x = true} × List (Request n)
def tag (v : Node S) := v.1.val

/-- Answer the first outstanding demand. Distribute all remaining ones
    to the children. An empty list starts a new round. -/
def Plan (v : Node S) (f : Bool → Node S) :=
  plus n (tag (f false)) (tag (f true)) = tag v ∧
  match v.2 with
  | [] => ∀ b, (f b).2 = Enum.items
  | g :: gs => (∀ b, (f b).2.length = gs.length) ∧
    (g.Asked (tag v) → g.Fits (tag (f false)) (tag (f true))) ∧
    ∀ q ∈ gs, q.Asked (tag v) →
      ∃ l ∈ (f false).2, ∃ r ∈ (f true).2, l.Asked (tag (f false)) ∧ r.Asked (tag (f true)) ∧
        ∀ a b c d, l.Fits a b → r.Fits c d → q.Fits (plus n a c) (plus n b d)

theorem plan (h : Supported S) (v : Node S) : ∃ f, Plan v f := by
  rcases v with ⟨s,_|⟨g,gs⟩⟩
  · refine ⟨(fun b => (if b then ⟨empty n,h.1⟩ else s,Enum.items)),?_,?_⟩
    · exact plus_empty s.val
    · exact fun _ => rfl
  · have choose : ∃ x y : {x // S x = true}, plus n x.val y.val = s.val ∧
        (g.Asked s.val → g.Fits x.val y.val) := by
      by_cases a : g.Asked s.val
      · obtain ⟨x,y,p,q,e,t⟩ := (h.2 _ s.property).2.2 g a
        exact ⟨⟨x,p⟩,⟨y,q⟩,e,fun _ => t⟩
      · exact ⟨s,⟨_,h.1⟩,plus_empty _,fun t => False.elim (a t)⟩
    obtain ⟨x,y,sum,fits⟩ := choose
    obtain ⟨l,a⟩ := Classical.axiomOfChoice (fun q : Request n => q.send x.val y.val)
    obtain ⟨r,b⟩ := Classical.axiomOfChoice a
    let f (c : Bool) : Node S := if c then (y,gs.map r) else (x,gs.map l)
    refine ⟨f,sum,?_⟩
    change (∀ c, (f c).2.length = gs.length) ∧ _ ∧ _
    refine ⟨by intro c;cases c <;> simp [f],fits,?_⟩
    intro q m e
    exact ⟨l q,List.mem_map.mpr ⟨q,m,rfl⟩,r q,List.mem_map.mpr ⟨q,m,rfl⟩,
      b q (by rw [sum];exact e)⟩

noncomputable def net (h : Supported S) : Net n where
  I := Node S
  tag := tag
  child v := (plan h v).choose
  plus_eq v := (plan h v).choose_spec.1
  dead v := (h.2 _ v.1.property).1
  trivial v := (h.2 _ v.1.property).2.1

variable (h : Supported S)
theorem planned (v : Node S) : Plan v ((net h).child v) :=
  (plan h v).choose_spec

theorem pending (v : Node S) (q : Request n) (m : q ∈ v.2) :
    (net h).Answers v q := by
  generalize ek : v.2.length = k
  induction k generalizing v q with
  | zero => simp [List.eq_nil_of_length_eq_zero ek] at m
  | succ k ih =>
    have e := (planned h v).2
    cases hq : v.2 with
    | nil => simp [hq] at m
    | cons g gs =>
      rw [hq] at e m ek
      have eq := Nat.succ.inj ek
      obtain ⟨lengths,fits,send⟩ := e
      intro ask
      rcases List.mem_cons.mp m with rfl | t
      · refine ⟨_,_,Net.Cut.fork (.left _) (.right _),?_⟩
        rw [plus_empty,empty_plus]
        exact fits ask
      · obtain ⟨l,u,r,w,a,b,z⟩ := send q t ask
        obtain ⟨i,j,x,p⟩ := ih _ l u ((lengths false).trans eq) a
        obtain ⟨c,d,y,o⟩ := ih _ r w ((lengths true).trans eq) b
        exact ⟨_,_,.fork x y,z i j c d p o⟩

theorem full : (net h).Full := by
  intro v
  change Node S at v
  generalize eq : v.2.length = k
  induction k generalizing v with
  | zero =>
    apply Net.extend
    intro b g
    apply pending
    have t := (planned h v).2
    rw [List.eq_nil_of_length_eq_zero eq] at t
    rw [t b]
    exact Enum.mem _
  | succ k ih =>
    apply Net.extend
    intro b
    apply ih
    have t := (planned h v).2
    cases e : v.2 with
    | nil => simp [e] at eq
    | cons g gs =>
      rw [e] at t eq
      exact (t.1 b).trans (Nat.succ.inj eq)

end Schedule
end FrontierResearch.Tarski
