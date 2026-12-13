# Independent paper reconstruction

13 December 2026. A fresh Codex reader consulted the [original question](https://tlca.di.unito.it/opltlca/problem13.pdf), the [compiler paper](../paper/compiler.tex), the [recognition paper](../paper/recognition.tex) and the [overview](../paper/inhabitation.tex) before reading Lean. The integrator recorded this summary for [issue 80](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/issues/80). The reader performed no builds or edits.

## First reading

The reader reconstructed the proof through finite clauses for typing and closure, fair enumeration of proof scripts, compilation of each trial to bit stacks and simulation by a two-sided tape. The target is existence of an accepting run on a canonical word. The earlier diagonal argument excludes a separate machine for the complementary instances. The construction adds a positive machine.

The initial concerns were arbitrary tree substitutions, typing a free term at universal type, different witnesses for an intersection, scope at depth zero, truncated scripts, premise order, failed tape lookups, uniformity in the theory header and the quantifier over partial machines.

## Comparison with Lean

The reader then compared the argument with [2f0f6c5](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/commit/2f0f6c571451d5c2af4a2f0d0402558db5b87363). The judgment clauses retain a common subject and a separate scope test. Total tree decoding and constructor checks handle malformed substitutions. Scripts for the children work in front of arbitrary remaining scripts and pending goals. The ordered-table argument carries the same header through all typing steps. The tape simulation proves reflection as well as preservation. The reader found no mathematical counterexample or missing premise in the stated acceptance theorem.

The key comparisons were [indexed_candidate and indexed_iff](../formal/FrontierResearch/Compiler/Indexed.lean), [engine_iff](../formal/FrontierResearch/Compiler/Loop.lean), [machine_iff](../formal/FrontierResearch/Compiler/Simulate.lean), [the search endpoints](../formal/FrontierResearch/Compiler/Compile.lean), [extension_iff](../formal/FrontierResearch/Compiler/Extension.lean) and the [independent statements](../formal/Contracts.lean). Identity, the negative atom, the open top example, the recursive pair and a direct tape fixture agreed with the paper.

## Changes after review

- Bound the system and mode explicitly and linked the original search.
- Stated the strict decrease of the remaining trace after a failed trial. The initial jump appears directly in the definition of the engine.
- Listed the fixed, joint and alphabet-restricted domains and made the finite rule presentation assumption explicit.
- Distinguished the earlier diagonal proof from the new positive result.
- Added this record to complete the review links.

The separate [technical audit](compiler-source.md) discusses undeclared states and the precise source judgments.

The reader rechecked pages 1, 3 and 4 after the edits against the classification and negative theorems. All five points were resolved. No blocking objection remained.
