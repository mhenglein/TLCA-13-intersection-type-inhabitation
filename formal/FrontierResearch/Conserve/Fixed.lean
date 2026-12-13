import FrontierResearch.Conserve.Candidates

namespace FrontierResearch.Conserve
open Rules Sys Ty Recursive.Machine

def P : H := phi (by intro e; cases e)
abbrev Below (X Y : Pred) := ∀ {Γ c}, X Γ c → Y Γ c

variable {X Y : Pred}

theorem toW (x : Candidate w X) (y : Candidate P Y) : Candidate w (Fn Y X) :=
  changeTy (arrow y x) (.hlIn _ (.inl rfl)) (.hlOut _ (.inl rfl))

theorem toP (x : Candidate w X) (y : Candidate P Y) : Candidate P (Fn X Y) :=
  changeTy (arrow x y) (.phiIn _) (.phiOut _)

/-- The second component is ordered by reverse inclusion. -/
structure Pre (X Y : Pred) : Prop where
  fst : Candidate w X
  snd : Candidate P Y
  down : Below (Fn Y X) X
  up : Below Y (Fn X Y)

def Least (A : H) : Pred := fun Γ c => ∀ X, Candidate A X → X Γ c

theorem minimum (A : H) : Candidate A (Least A) where
  more e h X x := x.more e (h X x)
  back s h X x := x.back s (h X x)
  reflect n t _ x := x.reflect n t
  read h := h _ (maximum A)

theorem seed : Pre (Stable w) (Least P) where
  fst := maximum _
  snd := minimum _
  down := (toW (maximum _) (minimum _)).read
  up h := h _ (toP (maximum _) (minimum _))

def W : Pred := fun Γ c => ∀ X Y, Pre X Y → X Γ c
def F : Pred := fun Γ c => ∃ X Y, Pre X Y ∧ Y Γ c

theorem wc : Candidate w W where
  more e h X Y u := u.fst.more e (h X Y u)
  back s h X Y u := u.fst.back s (h X Y u)
  reflect n t _ _ u := u.fst.reflect n t
  read h := h _ _ seed

theorem fc : Candidate P F where
  more e h := by
    obtain ⟨X,Y,u,v⟩ := h
    exact ⟨X,Y,u,u.snd.more e v⟩
  back s h := by
    obtain ⟨X,Y,u,v⟩ := h
    exact ⟨X,Y,u,u.snd.back s v⟩
  reflect n t := ⟨_,_,seed,seed.snd.reflect n t⟩
  read h := by
    obtain ⟨X,Y,u,v⟩ := h
    exact u.snd.read v

theorem pre : Pre W F where
  fst := wc
  snd := fc
  down h X Y u := u.down (fun Δ e c y => h Δ e c ⟨X,Y,u,y⟩ X Y u)
  up h Δ e c w := by
    obtain ⟨X,Y,u,v⟩ := h
    exact ⟨X,Y,u,u.up v Δ e c (w X Y u)⟩

theorem image : Pre (Fn F W) (Fn W F) where
  fst := toW wc fc
  snd := toP wc fc
  down h Δ e c v := pre.down (h Δ e c (pre.up v))
  up h Δ e c v := pre.up (h Δ e c (pre.down v))

theorem w_eq : W = Fn F W := by
  funext Γ c
  exact propext ⟨fun h => h _ _ image,pre.down⟩

theorem f_eq : F = Fn W F := by
  funext Γ c
  exact propext ⟨pre.up,fun h => ⟨_,_,image,h⟩⟩

theorem stable_sub {A B : H} {Γ c} (s : Sub A B) (h : Stable A Γ c) : Stable B Γ c := by
  intro Δ e safe
  obtain ⟨m,r,t⟩ := h Δ e safe
  exact ⟨m,r,.sub t s⟩

/-- Intersecting the two inputs and taking their union on the other side
    gives a pre-fixed pair. This proves the additional axiom ω ≤ φ. -/
theorem separated : Pre (fun Γ c => W Γ c ∧ F Γ c) (fun Γ c => W Γ c ∨ F Γ c) where
  fst := {
    more := fun e h => ⟨wc.more e h.1,fc.more e h.2⟩
    back := fun s h => ⟨wc.back s h.1,fc.back s h.2⟩
    reflect := fun n t => ⟨wc.reflect n t,fc.reflect n (stable_sub (.wPhi _) t)⟩
    read := fun h => wc.read h.1
  }
  snd := {
    more := fun e h => h.imp (wc.more e) (fc.more e)
    back := fun s h => h.imp (wc.back s) (fc.back s)
    reflect := fun n t => .inr (fc.reflect n t)
    read := fun h => h.elim (fun u => stable_sub (.wPhi _) (wc.read u)) fc.read
  }
  down h :=
    ⟨pre.down (fun Δ e c v => (h Δ e c (.inr v)).1),
     ⟨_,_,image,fun Δ e c v => (h Δ e c (.inl v)).2⟩⟩
  up h Δ e c v :=
    h.imp (fun z => (z _ _ image) Δ e c v.2)
      (fun z => pre.up z Δ e c v.1)

theorem included : Below W F :=
  fun h => (h _ _ separated).2

end FrontierResearch.Conserve
