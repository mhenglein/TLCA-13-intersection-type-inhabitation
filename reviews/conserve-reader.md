# Independent reconstruction of the conservativity proof

13 December 2026, [issue 29](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/issues/29). Starting from the original statement, the source rules and d91a56a, a fresh mathematical reader found no counterexample and passed the stated scope. They initially objected that the arrow quantifier should range only over safe codes. They also requested explicit lemmas for inversion and deletion.

On reconsideration the reader withdrew the first objection. For a neutral operator and a passing argument the whole application is neutral. To obtain stability in a given extension, readback is required only where the application is safe. Then both components are safe and the two typings combine by application. Thus the neutral lower bound applies, even though the argument quantifier is unrestricted. The reader requested that this be made explicit.

[The revision at b2f3593](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/blob/b2f3593/output/pdf/conserve.pdf) gives that argument and separates the two lemmas on page 2. The scope of the Lean statements is unchanged. The [source reviewer](conserve-source.md) separately checked the implementation.

A second mathematical reader on issue 31 independently reconstructed d91a56a against the original problem and Alessi before checking the separate substitution example. They agreed with the two orders, fixed point, unrestricted interpretation at Ω and dummy-variable argument and found no ordinary-proof gap. They flagged missing audit registration in the individual worktrees. The combined inventory adds all four Conserve modules and the formal entry imports the reduction.
