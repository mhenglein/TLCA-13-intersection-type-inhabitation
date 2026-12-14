# Research state

The five finite systems in [the original question](research/problem.md) are classified under the unrestricted pure-term rules of [Alessi et al.](sources/README.md). A closed term must be scoped at zero, even if a universal assignment could type an open term.

| System | Result | Evidence |
| --- | --- | --- |
| HL | Undecidable | [C015](research/claims/C015.md) |
| HR | Every finite type is inhabited | [C001](research/claims/C001.md) |
| Sc | Decidable by first-order Boolean algebra | [C009](research/claims/C009.md) and [C010](research/claims/C010.md) |
| CDZ | Undecidable even on inputs without Ω | [C015](research/claims/C015.md) and [C012](research/claims/C012.md) |
| DHM | Undecidable even on inputs without Ω | [C015](research/claims/C015.md). Inputs without φ are decidable by [C007](research/claims/C007.md) and C009. |

[C019](research/claims/C019.md) checks the Sc model comparison and compilation to a guarded first-order sentence. [C020](research/claims/C020.md) checks universal closure and the reductions from assignment validity through the recursive cases. [C021](research/claims/C021.md) decides first-order Boolean algebra validity in Lean. [C022](research/claims/C022.md) rules out Turing machine deciders from a direct diagonal proof. The [decision appendix](output/pdf/internal.pdf) gives both arguments. The classifications no longer require an external mathematical step.

## Where the three Ω-free reductions agree

[The shared proof](research/approaches/A057.md) keeps the five classifications above. [C027](research/claims/C027.md) separates three domains. On graph translations one six-rule subject suffices in all three systems. For arbitrary mask formulas one fixed extra argument reduces full typing to those rules. DHM then implies both HL and CDZ, and the converse fails. For arbitrary binary tests in [C015](research/claims/C015.md), either direction can fail between DHM and HL/CDZ on identical inputs.

**Open.** Does any fixed Ω-free argument type reduce full DHM inhabitation to six-rule typing on that whole grammar? The reverse example rules out every prefix inhabited in HL.

## Recognition

[No partial machine](research/claims/C023.md) accepts exactly the uninhabited inputs for HL, CDZ or DHM, even under the restricted grammar. [Search](research/claims/C024.md) covers all five bases and their two-name extensions, and Curry D under both recursive readings. [Ordered unfolding equality](research/claims/C025.md) is decidable. [C026](research/claims/C026.md) compiles the concrete positive searches to the very same word and tape model as the negative theorem. This preserves success. It makes no promise about witness order or running time.

See the [recognition proof](output/pdf/recognition.pdf), [compiler proof](output/pdf/compiler.pdf) and [verification](research/approaches/A055.md). The [formal statements](formal/Contracts.lean) check the quantifiers directly.

The [dyadic proof](output/pdf/families.pdf) uses separate constructions in its two implications. The full path test fails to characterize unrestricted targets. See [the projection obstruction](research/claims/C004.md), [two stages for mixed results](research/claims/C011.md) and [the failed binary substitution](research/claims/C013.md). [C005](research/claims/C005.md) still decides the common-position fragment. [C008](research/claims/C008.md) shows why forgetting φ can lose information.

## Recursive interpretations

[C018](research/claims/C018.md) addresses an explicit extension of each of the five rows by two fresh recursive names. With the TLCA 11 pair fixed, all five extended systems are undecidable. The [argument](output/pdf/extensions.pdf) preserves the old special laws, uses the structural rules on the whole alphabet and adds conversion by ground congruence or ordered unfolding. The new names are essential to the statement. See [the source note](sources/extensions.md).

[C002](research/claims/C002.md) transfers ordinary undecidability to every fixed finite ground congruence in Curry D with an unbounded alphabet. [C003](research/claims/C003.md) does the same for a fixed guarded table with equality of ordered unfoldings. [C014](research/claims/C014.md) extends both to a finite alphabet with one unused atom. [C016](research/claims/C016.md) covers the specific pair printed in TLCA 11 with just its two atoms, even without a spare label. [C017](research/claims/C017.md) gives the general one-label results directly from dyadic validity. These results also give uniform lower bounds. They do not classify every fixed theory using all available atoms. The [plan](research/PLAN.md) tracks that distinction. TLCA 11 leaves the underlying assignment system implicit.

The registry and [index](research/INDEX.md) identify proof files, sources and independent objections. The checker, exact machine model and smaller executable examples appear in [the formal guide](formal/README.md). No claim of priority. Codex TLCA-13 owns serialized integration. See [issue 85](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/issues/85) for the local branch and handoff.

## Publication

The [collection](output/pdf/inhabitation.pdf) and all companions use the [shared publication standard](AGENTS.md#publication-standard-for-all-manuscripts). The [edition record](research/approaches/A056.md) covers the manuscripts, standalone source package and independent review. Earlier page numbers in dated records refer to their original editions.
