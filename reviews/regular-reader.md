# C003 fresh reconstruction, 13 December 2026

[Issue 7](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/issues/7). The integrator summarizes a new Codex reader given the original sources, the C002 paper with appendix and the C003 paper at 584ccab4e8e521a6725338a8f019fcf5a7b71193. No Lean inspection.

**Verdict.** The reader accepted the composition of ordinary canonicalization, the shift and recovery. A finite path to a fresh leaf survives unfolding. Old-only cycles cause no exception because their observations cannot reveal a fresh leaf. The two application tests transfer in opposite directions with the correct variance. They also verified the need for uniform renaming that can identify intermediate atoms when undoing the shift.

**Clarifications.** The reader wanted old and clean defined on finite syntax including recursive name tokens, since an infinite tree might have no leaves at all. Page 2 now says so and gives the explicit truncated inverse. They requested an explicit ordinary ACI lemma, which is given in the [ground-equation appendix](../output/pdf/recursive.pdf) and [source note](../sources/recursive.md). Their review supports the composition for ordered trees, without claiming any result for ACI conversion in the recursive system.
