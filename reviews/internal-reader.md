# Independent reconstruction of the decision appendix

13 December 2026. Integrator summary of the read-only review by `internal_reader` for [issue 68](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/issues/68). The reader started from [TLCA 13](https://tlca.di.unito.it/opltlca/problem13.pdf), [the classification](../paper/inhabitation.tex) and [the four-page appendix](../paper/internal.tex) before opening Lean. The reader did no builds or edits.

## Reconstruction

The question is closed inhabitation for unrestricted finite inputs and pure terms. The prior rank results are separate. For the positive route, the reader tested a depth-one profile. A nonzero element always admits the two trivial cuts. The pair of positive bits appears exactly when that element has a proper nonzero part. Realizability has to cover all permitted cuts to turn a finite test into a decision over all algebras.

For the negative route the diagonal requires unique results on terminating runs. The graph must imply acceptance on a genuine free tree and must also validate every accepted input in arbitrary interpretations. A logical equivalence alone is insufficient. A program generating the syntax and a simulation for the stated machine model are essential.

## Comparison with Lean

The reader traced `Request.send`, `Schedule.full`, `Net.correct`, `spectrum`, `roots_iff`, `valid_iff` and `sc_iff`. The lower-bound check traced determinism, the diagonal, graph reflection, `generate_run`, `Hard.transfer` and `dyadic_hard`. The finite-table qualification is essential and supported. Correctness is required on serialized legal inputs, without an assumption about other words.

## Objections and response

1. The first draft compressed the proof that requests absent from the list are answered. Page 2 now separates two inductions on list length. In the second, the empty-list case uses a full list at each child. Positive lengths use the second induction at strictly shorter lists.
2. Page 4 now explicitly separates reflexive graphs, where the consequent of the outer implication is true, from the remaining graphs, where the false sentence has the desired interpretation.
3. The reader asked for page and link checks on the final copy. See [A051](../research/approaches/A051.md) for the comparison against all components.

No contrary example or dissent about the two conclusions was reported. This is a review of the argument, separate from the clean formal replay.
