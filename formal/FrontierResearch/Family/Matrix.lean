import FrontierResearch.Family.Bare
import FrontierResearch.Family.Columns

namespace FrontierResearch.Family
open Rules Ty
variable {s : Sys}

private def up (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => f i + 1

private def rename (f : Nat → Nat) : Tm → Tm
  | .var i => .var (f i)
  | .app m t => .app (rename f m) (rename f t)
  | .lam m => .lam (rename (up f) m)

private theorem rename_scope {m a b} {f : Nat → Nat}
    (e : ∀ i < a, f i < b) (d : Scoped a m) : Scoped b (rename f m) := by
  induction m generalizing f a b with
  | var i => exact e i d
  | app _ _ i j => exact ⟨i e d.1,j e d.2⟩
  | lam _ i =>
    apply i (f := up f) (a := a+1) _ d
    intro k h
    cases k with
    | zero => exact Nat.zero_lt_succ _
    | succ k => exact Nat.succ_lt_succ (e k (Nat.lt_of_succ_lt_succ h))

private theorem rename_bare {m} {Γ Δ : List (Ty s)} {X : Ty s} {f : Nat → Nat}
    (e : ∀ (i : Nat) A, Γ[i]? = some A → Δ[f i]? = some A) (d : Bare Γ m X) :
    Bare Δ (rename f m) X := by
  induction d generalizing Δ f with
  | var h => exact .var (e _ _ h)
  | app _ _ a b => exact .app (a e) (b e)
  | both _ _ a b => exact .both (a e) (b e)
  | left _ a => exact .left (a e)
  | right _ a => exact .right (a e)
  | lam _ a =>
    apply Bare.lam
    apply a (f := up f)
    intro i A h
    cases i with
    | zero => exact h
    | succ i => exact e i A h

structure Matrix (s : Sys) where
  width : Nat
  ctx : Row → List (Ty s)
  size : ∀ r, (ctx r).length = width
  finite : Small ctx

namespace Matrix
variable {M N : Matrix s} {A B C D : Column s}

def Solves (M : Matrix s) (A : Column s) :=
  ∃ t, Scoped M.width t ∧ ∀ r, Bare (M.ctx r) t (A r)

def Lost (M : Matrix s) := ¬ M.Solves (fun _ => w)

def Ext (M N : Matrix s) := ∀ X, M.Solves X → N.Solves X

theorem Ext.refl (M : Matrix s) : M.Ext M := fun _ a => a

theorem Ext.trans {O : Matrix s} (a : M.Ext N) (b : N.Ext O) : M.Ext O :=
  fun _ h => b _ (a _ h)

def push (M : Matrix s) (A : Column s) (h : Small A) : Matrix s :=
  ⟨M.width+1,fun r => A r :: M.ctx r,fun r => congrArg Nat.succ (M.size r),
   combine List.cons h M.finite⟩

theorem ext_push (M : Matrix s) (a : Small A) : M.Ext (M.push A a) := by
  rintro X ⟨t,c,h⟩
  exact ⟨rename Nat.succ t,rename_scope (fun _ => Nat.succ_lt_succ) c,
    fun r => rename_bare (f := Nat.succ) (fun _ _ v => v) (h r)⟩

theorem new_var (M : Matrix s) (a : Small A) : (M.push A a).Solves A :=
  ⟨.var 0, Nat.zero_lt_succ M.width, fun _ => .var rfl⟩

def gateCol (A B C D : Column s) : Column s :=
  fun r => meet (arr (A r) (arr (B r) w)) (arr (C r) (arr (D r) w))

/-- A failed gate permits adding both inputs selected by one fresh bit. -/
theorem extend (h : ¬ M.Solves (gateCol A B C D)) (a : Small A) (b : Small B)
    (c : Small C) (d : Small D) :
    ∃ (N : Matrix s) (x : Mask), M.Ext N ∧ N.Lost ∧
      N.Solves (pick x A C) ∧ N.Solves (pick x B D) := by
  obtain ⟨i,u⟩ := M.finite
  obtain ⟨j,v⟩ := combine Prod.mk (combine Prod.mk a b) (combine Prod.mk c d)
  let k := max i j
  let x := Mask.var k
  have ac := pick_small x a c
  have bd := pick_small x b d
  let L := M.push _ ac
  let N := L.push _ bd
  refine ⟨N,x,(ext_push M ac).trans (ext_push L bd),?_,
    ext_push L bd _ (new_var M ac),new_var L bd⟩
  rintro ⟨t,scope,body⟩
  apply h
  refine ⟨.lam (.lam t),scope,?_⟩
  intro r
  have step (bit : Bool) :
      Bare ((if bit then B r else D r) :: (if bit then A r else C r) :: M.ctx r) t w := by
    have l := u k (Nat.le_max_left ..) r bit
    have q := v k (Nat.le_max_right ..) r bit
    simp only [Prod.mk.injEq] at q
    have f : Bare (pick x B D (setBit r k bit) :: pick x A C (setBit r k bit) ::
        M.ctx (setBit r k bit)) t w := body _
    simp only [pick,x,Mask.run,show setBit r k bit k = bit by simp [setBit],l,
      q.1.1,q.1.2,q.2.1,q.2.2] at f
    exact f
  exact .both (.lam (.lam (step true))) (.lam (.lam (step false)))

theorem exclude_on (lost : M.Lost) (f : M.Solves (gateCol A B C D)) (x : Row → Bool)
    (a : M.Solves (fun r => if x r then A r else C r)) (b : M.Solves (fun r => if x r then B r else D r)) : False := by
  obtain ⟨m,sm,g⟩ := f
  obtain ⟨t,st,h⟩ := a
  obtain ⟨u,su,k⟩ := b
  apply lost
  refine ⟨.app (.app m t) u,⟨⟨sm,st⟩,su⟩,?_⟩
  intro r
  have op : Bare (M.ctx r) m (arr (if x r then A r else C r) (arr (if x r then B r else D r) w)) := by
    cases e : x r
    · exact .right (g r)
    · exact .left (g r)
  exact .app (.app op (h r)) (k r)

theorem exclude (lost : M.Lost) (f : M.Solves (gateCol A B C D)) (x : Mask)
    (a : M.Solves (pick x A C)) (b : M.Solves (pick x B D)) : False :=
  exclude_on lost f x.run a b

end Matrix
end FrontierResearch.Family
