# Adversarial review of the two structures

13 December 2026. [Issue 36](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/issues/36). An independent mathematical reviewer challenged [the initial outline](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/blob/303fb51/research/approaches/A021.md). They judged it incomplete, with two apparent counterexamples.

First, a path choice from ω ∩ φ could select ω on precisely the streams with infinitely many 1 bits. This subset has no finite support. Second, a predicate accepting just the empty set does not justify padding in HL and CDZ. The rows ω, ω, ω → φ have a padded input φ, φ, ω. Such a predicate rejects both the output and the padded input. The test can then pass without an accepted output.

Both examples are valid warnings. The reviewer **withdrew both objections** once the two implications were separated explicitly. Only the graph-to-failure proof invokes the path test. That proof has all subsets and self-duality. The failure-to-graph direction builds an arbitrary predicate on syntax and uses a direct lemma for the binder. The [outline](../research/approaches/A021.md) now emphasizes this distinction.

The reader also requested uniform bounds, actual compiler equations, preservation of earlier witnesses under weakening, support of fresh-coordinate substitutions, coverage of all translated tests, and a direct graph representation proof. These are independent obligations. The outline review by itself does not validate either the paper or Lean.
