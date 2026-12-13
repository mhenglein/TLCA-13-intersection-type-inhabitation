# Independent source and Lean audit of the two reductions

13 December 2026. Read-only agent `bridge_source` for [issue 55](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/issues/55). Integrator summary. The reviewer checked A033–A036 and then the full proof sources at [a81c857](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/tree/a81c857a25982307f1e436f9d143085d3cdc4d3e/formal/FrontierResearch). No code edits or builds by the reviewer. Independent mathematical reconstruction is [separate](bridges-reader.md).

## First reading

* [Hostert, Dudenhefner and Kirst](https://doi.org/10.4230/LIPIcs.ITP.2022.19), Problem 6 and Theorems 36 and 58, require Tarski validity under all assignments. The restricted syntax has one binary predicate, implication and universal quantification. No equality, function symbol, finite-model or Kripke hypothesis enters. The reviewer checked the de Bruijn order and unused slots in [Closure](../formal/FrontierResearch/Family/Closure.lean).
* The reviewer matched [Algebra](../formal/FrontierResearch/Boolean/Algebra.lean) against [Jeřábek, Definition 1 and Theorem 18](https://users.math.cas.cz/~jerabek/teaching/decidable/boolean.pdf). All eight identities and both directions of the grouped split rule are present. No atomicity or completeness is assumed. A tower can lose rows. The reverse tower is constructed for each fixed finite formula.
* The reviewer flagged the original small-carrier statements, the different empty-domain conventions and the need to keep the nontriviality guard inside the output. The first report also conflated the endpoint of `Boolean.reduction` with the later composition. The reviewer corrected this on the second reading.

## Final verdict

Pass on the stated reductions. The check found no counterexample.

* [Carriers](../formal/FrontierResearch/Family/Carriers.lean) proves `transfer` between arbitrary levels by pulling the relation back to finite terms closed under witnesses. Equality-free syntax permits repeated denotations. `any_carrier` connects arbitrary assignment validity to the original source used in [Applications](../formal/FrontierResearch/Family/Applications.lean). `any_closed` connects it directly to closed validity. An assignment supplies nonemptiness, while an empty domain has no assignments.
* The finite test of [Sentence](../formal/FrontierResearch/Boolean/Sentence.lean) uses tower validity. [Comparison](../formal/FrontierResearch/Boolean/Comparison.lean) obtains algebraic validity at every universe, using [threads](../formal/FrontierResearch/Boolean/Limit.lean) at the corresponding level. [FirstOrder](../formal/FrontierResearch/Boolean/FirstOrder.lean) appends the new tuple after old variables, weakens the old terms and uses each new index in order. The singleton binders, coverage, disjointness, parent test and guard implement the intended split semantics including empty menus and invalid labels.
* [Decision](../formal/FrontierResearch/Boolean/Decision.lean) gives the unconditional equivalence to the guarded sentence. Constants ensure nonempty carriers. The trivial algebra is allowed. The empty-menu control fails there without the guard. A supplied checker is a hypothesis only in the separate algorithm composition.

Classical witness choice belongs to the semantic proofs. The two syntactic translations are structural. No published decision or undecidability result was imported as an axiom.
