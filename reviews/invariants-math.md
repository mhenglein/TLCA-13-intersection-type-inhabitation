# Independent check of the finite bounds

[Issue 24](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/issues/24), 13 December 2026. A separate reader checked the argument at b1837e2, including infinite levels, infinite counts, flags, null cells and unary splits. They found no counterexample. When the parent level collapses, one child can absorb all lower levels. At a retained level, the sum of the path caps guarantees a saturated child for any surplus. This is why the sum suffices even if the parent count is infinite.

The reader requested an explicit reference for realization of infinite invariants, elementary extensions over the original cell parameters and clarity that lists are compared after each path's clipping. The [appendix](../output/pdf/invariants.pdf) now gives those details with Jeřábek's Corollary 20. Their finite spot checks were supporting diagnostics only. The proof uses the splitting lemma for all possible levels and counts.
