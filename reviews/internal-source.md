# Source and declaration audit of the two decision proofs

13 December 2026. Independent read-only review by `definition_check` for [issue 68](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/issues/68). Integrator summary of the review. No build was delegated to this reviewer.

## First pass

The reviewer compared the [original question](https://tlca.di.unito.it/opltlca/problem13.pdf) and both [published statements](../sources/internal.md) with 35d85a8 (Tarski) and 06548d9 (graph semantics). Rank results are prior work. The formal target remains an explicitly scoped term in the empty context.

* [BA](../formal/FrontierResearch/Boolean/Algebra.lean) has the signature and eight identities of Jeřábek Definition 1. The singleton is included. The partition problem requires nontriviality. The guard is inside the emitted sentence, checked by `guard_needed` and `bool_refutes`. The target uses only individual quantification. `roots_iff` and `spectrum` cover infinite models as required. The evaluator proves the conclusion of Theorem 18. Its correctness and its cost are separate matters.
* [The dyadic language](../formal/FrontierResearch/Family/Closure.lean) matches Hostert, Dudenhefner and Kirst’s unrestricted assignment validity. The restriction to nonempty domains in the closed representation follows from an assignment at zero. [Carriers](../formal/FrontierResearch/Family/Carriers.lean) permits changes of universe. Five free marker variables occur before closure. The false sentence is an encoding and the fully reflexive case is handled by the outer implication. No graph restriction enters the definition of validity.
* At the first graph revision the syntactic program for generating varying queries remained outstanding. A logical equivalence alone cannot transfer an algorithmic impossibility.

## Follow-up and limits

The second pass at [867571e](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/commit/867571e0aa19416d68f214ad19af1d51ba7be499) found that `generate_run`, `dyadic_hard`, `family_run` and the lower-bound declarations close that gap. The reviewer checked the injective prefix serialization, the two-sided machine data, both halts, the loader, and the general transition compiler. `realizes` handles every finite table. The final theorem discharges both hypotheses of the intermediate simulation. No external theorem parameter or extra axiom was identified.

The reviewer asked for an explicit machine model and the precise input promise. The appendix and formal guide now specify the finite deterministic table and the two input symbols. Malformed words are outside the promise. `WellFormed` bounds the table entries without requiring at least three declared symbols. This broadens the quantified class, which includes all standard tables with symbols 0, 1 and 2. There is no claimed mechanized equivalence with all models of computation.

At [4de8608](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/commit/4de8608deb7e83886ceeb259cb9eb2c67d9a16aa) the reviewer accepted the fixed-slice argument and flagged the absence of concrete theory headers. [cabe74b](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/commit/cabe74bc6542bd9d1b1f5fd131d611de0ec558d7) supplies both encodings. In particular the proof fields of a guarded table never appear in its finite code.

The reviewer rechecked the six new declarations at cabe74b. Ground lists have injective encodings. For tables, equality of codes entails equality of bounds and of the induced conversion relations, which suffices for the property. The reviewer found no remaining substantive encoding gap. There is no claim of reconstructing arbitrary Lean records with unobserved function values from a byte string. [The prefix parser](../formal/FrontierResearch/Computability/Tape.lean) recovers trees. The lower bounds use a promise of valid inputs.
