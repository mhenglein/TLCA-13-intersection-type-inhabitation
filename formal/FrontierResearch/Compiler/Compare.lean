import FrontierResearch.Compiler.Emit

namespace FrontierResearch.Compiler
open Computability
namespace Verification

def bad := one 4 true
def checkHead := Cmd.whilePop 7 .done (.pop 3 bad .done bad) (.pop 3 bad bad .done)

inductive Strip : Word → Word → Word → Word → Word → Prop where
  | nil : Strip [] p e p e
  | short : Strip t [] (true::e) u v → Strip (b::t) [] e u v
  | hit : Strip t p e u v → Strip (b::t) (b::p) e u v
  | miss : b ≠ c → Strip t p (true::e) u v → Strip (b::t) (c::p) e u v

variable {x w p e h u v : Word}

theorem Strip.total (h p e : Word) : ∃ u v, Strip h p e u v := by
  induction h generalizing p e with
  | nil => exact ⟨_,_,.nil⟩
  | cons b h ih =>
    cases p with
    | nil =>
      obtain ⟨_,_,a⟩ := ih [] (true::e)
      exact ⟨_,_,.short a⟩
    | cons c p =>
      by_cases g : b = c
      · subst c
        obtain ⟨_,_,a⟩ := ih p e
        exact ⟨_,_,.hit a⟩
      · obtain ⟨_,_,a⟩ := ih p (true::e)
        exact ⟨_,_,.miss g a⟩

theorem Strip.clean (a : Strip h p e u v) (z : v = []) : e = [] ∧ p = h ++ u := by
  induction a with
  | nil => exact ⟨z,rfl⟩
  | short _ ih | miss _ _ ih => cases (ih z).1
  | hit _ ih => exact ⟨(ih z).1, by rw [(ih z).2,List.cons_append]⟩

theorem Strip.exact (h p e) : Strip h (h ++ p) e p e := by
  induction h with
  | nil => exact .nil
  | cons _ _ ih => exact .hit ih

theorem strip_run {a : Regs} {s : Word} (r : Strip h p e u v) :
    Run checkHead (frame x w s p e [] [] h a) (box x w s u v a) := by
  induction r with
  | nil => exact .whileEmpty rfl (.done _)
  | @short t e _ _ b _ ih =>
    cases b
    · apply CExec.whileFalse (w := t) rfl _ ih
      simp only [frame,put_head,put_tail]
      apply CExec.popEmpty rfl
      apply CExec.push
      simp only [here,there,put_head,put_tail]
      exact .done _
    · apply CExec.whileTrue (w := t) rfl _ ih
      simp only [frame,put_head,put_tail]
      apply CExec.popEmpty rfl
      apply CExec.push
      simp only [here,there,put_head,put_tail]
      exact .done _
  | @hit t p _ _ _ b _ ih =>
    cases b
    · apply CExec.whileFalse (w := t) rfl _ ih
      simp only [frame,put_head,put_tail]
      apply CExec.popFalse (w := p) rfl
      simp only [put_head,put_tail]
      exact .done _
    · apply CExec.whileTrue (w := t) rfl _ ih
      simp only [frame,put_head,put_tail]
      apply CExec.popTrue (w := p) rfl
      simp only [put_head,put_tail]
      exact .done _
  | @miss b c t p _ _ _ ne _ ih =>
    cases b <;> cases c <;> try contradiction
    · apply CExec.whileFalse (w := t) rfl _ ih
      simp only [frame,put_head,put_tail]
      apply CExec.popTrue (w := p) rfl
      apply CExec.push
      simp only [here,there,put_head,put_tail]
      exact .done _
    · apply CExec.whileTrue (w := t) rfl _ ih
      simp only [frame,put_head,put_tail]
      apply CExec.popFalse (w := p) rfl
      apply CExec.push
      simp only [here,there,put_head,put_tail]
      exact .done _

end Verification

end FrontierResearch.Compiler
