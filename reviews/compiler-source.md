# Independent source and implementation review

13 December 2026. A separate Codex reviewer read the [TLCA question](https://tlca.di.unito.it/opltlca/problem13.pdf), the operational definitions and the compiler through [c550dc0](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/commit/c550dc0) with the final endpoint files now at [2f0f6c5](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/commit/2f0f6c571451d5c2af4a2f0d0402558db5b87363). This was a read-only technical audit. The integrator ran the clean check separately. The notes summarize the review and the follow-up test.

## Findings

The reviewer found no counterexample to the finite-proof engine or sparse tape simulation. [The engine](../formal/FrontierResearch/Compiler/Loop.lean) has a finite trial for each candidate word. [The simulator](../formal/FrontierResearch/Compiler/Simulate.lean) relates acceptance for all stack programs and all bit words, from the specified initial configurations. Underflow and the extra blank after a missed lookup were checked. The fixed prefix is one, zero, one, then the header word. The joint machine needs only one, zero. These give the identical query tree on the same type.

The reviewer checked the generated-table fixture, the empty-program loop, the positive identity and negative atom, free variables at top and the two outcomes for a recursive equation. The resulting machine recognizes success. Distinct halts and determinism do not imply that failures are rejected or that every run terminates. There is no assertion about arbitrary starting tapes.

## Objection and resolution

The reviewer questioned whether looking up a missing state name could give program counter zero and silently restart the machine. The reachable-target proof already supplies membership. We also tested the stronger statement for [Device](../formal/FrontierResearch/Compiler/Device.lean) itself. In pinned Lean, searching for 4 in the list 7, 9, 7 returns 3. In general the absent code equals the length of the nonempty list and cannot label an outgoing transition.

The following separate scratch check passed Lean 4.33.1 with warnings as errors. This review check is outside the project audit count. Run it after building the library, with `lake env lean -DwarningAsError=true` on a file containing the block.

```lean
import FrontierResearch.Compiler.Device
open FrontierResearch.Compiler
#eval [7,9,7].idxOf 4
example {α} [DecidableEq α] (d : Device α) (q : α) (h : q ∉ d.names) :
    d.pc (some q) = d.names.length ∧ d.pc (some q) ≠ 0 ∧
    ∀ t ∈ d.machine.transitions, t.state ≠ d.pc (some q) := by
  have e : d.pc (some q) = d.names.length :=
    Nat.le_antisymm (d.pc_le q) (Nat.le_of_not_gt fun a => h (List.idxOf_lt_length_iff.mp a))
  refine ⟨e,by simp [e,Device.names],?_⟩
  intro t m
  obtain ⟨r,hr,_,_,rfl⟩ := (d.mem_rows t).mp m
  rw [e]
  exact Nat.ne_of_lt (List.idxOf_lt_length_iff.mpr hr)
```

After checking the lookup law, the reader withdrew the objection. The two halts use the next two larger codes. No defect in the comment or the generic device construction remained.

## Scope recheck

The reader matched all five atom signatures and constant laws in `Rules.Sub`, including universal typing only in Sc, CDZ and DHM. Basic mode has lookup, abstraction, application, same-term intersection and both projections. The original full mode has the appropriate system preorder. Canonical finite type words and scope at depth zero are essential in the exported equivalences.

The second pass also distinguished equality, least ground congruence, and ordered bisimilarity of guarded tables. The latter two have separate fixed and joint machines. Natural labels, exactly two available labels, a single available label with the stated bounds, and the two new names over each of the five old signatures have distinct statements. The audit found no claim covering arbitrary recursive subtyping or an arbitrary opaque conversion implementation. The [separate release checks](../research/approaches/A055.md) cover the clean checkout and the axiom inventory.
