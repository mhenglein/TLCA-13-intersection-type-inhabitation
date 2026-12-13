import FrontierResearch.Compiler.Compare

namespace FrontierResearch.Compiler
open Computability
namespace Verification

def count (r : Clause) := max (arity r.head) (limit r.pre)

def applyRule (r : Clause) : Cmd :=
  .seq (assign (count r))
    (.seq (emit 7 r.head) (.seq checkHead (.seq (emitList 3 r.pre) (releaseVars (count r)))))

def select : Theory → Cmd
  | [] => bad
  | r :: rs => .pop 2 bad (applyRule r) (select rs)

def mark (x w s p e : Word) := box x w s p e emptyVars

variable {x w s p e u v t : Word} {L : Theory} {r : Clause}

theorem rule_run {f}
    (a : Run (assign (count r)) (mark x w s p e) (box x w t p e (values (count r) f)))
    (c : Strip (serialize (r.head.eval f)) p e u v) :
    Run (applyRule r) (mark x w s p e) (mark x w t (encoded f r.pre ++ u) v) := by
  refine seq a ?_
  have m : Ready 7 (count r) (box x w t p e (values (count r) f)) f := ready (by decide) (by decide)
  have m' : Ready 3 (count r) (box x w t u v (values (count r) f)) f := ready (by decide) (by decide)
  have b := emit_run m r.head (Nat.le_max_left ..)
  have d := emit_list m' r.pre (Nat.le_max_right ..)
  simp only [box,frame,here,there,put_head,put_tail,List.append_nil] at b d
  exact seq b (seq (strip_run c) (seq d (release_run _ _)))

/-- A clean transition consumes the head and queues exactly its premises. -/
def Rewrites (L : Theory) (p q : Word) :=
  ∃ r ∈ L, ∃ f t, p = serialize (r.head.eval f) ++ t ∧ q = encoded f r.pre ++ t

def TrialStep (L : Theory) (c : Cmd) (x w s p e : Word) :=
  ∃ t : Word, ∃ q v, t.length ≤ s.length ∧
    Run c (mark x w s p e) (mark x w t q v) ∧
    (v = [] → e = [] ∧ Rewrites L p q)

theorem rule_total (r : Clause) (x w s p e) : TrialStep [r] (applyRule r) x w s p e := by
  obtain ⟨f,t,h,a⟩ := assign_run (count r) x w s p e
  obtain ⟨u,v,c⟩ := Strip.total (serialize (r.head.eval f)) p e
  exact ⟨_,_,_,h,rule_run a c,fun z => ⟨(c.clean z).1,r,by simp,f,u,(c.clean z).2,rfl⟩⟩

theorem bad_run (x w s p e) :
    Run bad (mark x w s p e) (mark x w s p (true::e)) := by
  apply CExec.push
  simp only [mark,box,frame,here,there,put_head,put_tail]
  exact .done _

theorem select_total (L : Theory) (x w s p e) : TrialStep L (select L) x w s p e := by
  induction L generalizing s with
  | nil => exact ⟨_,_,_,Nat.le_refl _,bad_run ..,by simp⟩
  | cons r rs ih =>
    cases s with
    | nil => exact ⟨_,_,_,Nat.le_refl _,.popEmpty rfl (bad_run ..),by simp⟩
    | cons b s =>
      cases b
      · obtain ⟨t,q,v,h,a,g⟩ := rule_total r x w s p e
        refine ⟨t,q,v,Nat.le_succ_of_le h,.popFalse (w := s) rfl ?_,?_⟩
        · simp only [mark,box,frame,put_head,put_tail]
          exact a
        · intro z
          obtain ⟨l,r',m,d,y,f,k⟩ := g z
          exact ⟨l,r',List.mem_cons.mpr (.inl (List.mem_singleton.mp m)),d,y,f,k⟩
      · obtain ⟨t,q,v,h,a,g⟩ := ih s
        refine ⟨t,q,v,Nat.le_succ_of_le h,.popTrue (w := s) rfl ?_,?_⟩
        · simp only [mark,box,frame,put_head,put_tail]
          exact a
        · intro z
          obtain ⟨l,r',m,d,y,f,k⟩ := g z
          exact ⟨l,r',List.mem_cons_of_mem _ m,d,y,f,k⟩

theorem select_exact (m : r ∈ L) (f : Nat → Tree) :
    ∃ z : Word, ∀ x w s p : Word, Run (select L)
      (mark x w (z ++ s) (serialize (r.head.eval f) ++ p) [])
      (mark x w s (encoded f r.pre ++ p) []) := by
  induction m with
  | head =>
    refine ⟨false :: assignment f (count r),fun x w s p => ?_⟩
    apply CExec.popFalse (w := assignment f (count r) ++ s) rfl
    simp only [mark,box,frame,put_head,put_tail]
    exact rule_run (assign_exact _ _) (Strip.exact _ _ _)
  | tail _ _ ih =>
    obtain ⟨z,g⟩ := ih
    refine ⟨true :: z,fun x w s p => ?_⟩
    apply CExec.popTrue (w := z ++ s) rfl
    simp only [mark,box,frame,put_head,put_tail]
    exact g x w s p

end Verification

end FrontierResearch.Compiler
