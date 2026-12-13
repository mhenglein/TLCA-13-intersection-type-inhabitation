# Research plan

1. [A001](approaches/A001.md) records source conventions. The signature, preorder, universal assignment and term universe are fixed in [the problem](problem.md). Recheck the literature before a priority claim.
2. [C001](claims/C001.md) settles HR. [C009](claims/C009.md) gives the general Sc decision proof and [C010](claims/C010.md) gives the finite evaluator. Test infinite models as well as finite powersets.
3. [C015](claims/C015.md) reduces unrestricted first-order validity for one binary predicate to each of HL, CDZ and DHM. A closed input has the form B → ω. The compiler uses a common result on the two branches of every test. This is where the converse proof uses the special grammar. Preserve [C004](claims/C004.md), [C011](claims/C011.md) and [C013](claims/C013.md) as independent counterexamples to stronger converses.
4. [C007](claims/C007.md) still decides DHM inputs without φ via Sc. [C008](claims/C008.md) shows that erasing φ fails. [C012](claims/C012.md) gives a second route from the HL lower bound to CDZ. [C005](claims/C005.md) remains an algorithm on the atomic-input fragment.
5. [C002](claims/C002.md) and [C003](claims/C003.md) address two recursive readings of D. [C014](claims/C014.md) reduces the requirement to one unused atom. [C016](claims/C016.md) checks the exact two-label equations without a third atom, separately for both conversions. [C017](claims/C017.md) connects the raw map to C014 directly. A further classification of other fixed theories with no unused label would require hypotheses on those equations.

Keep any λI-only reading, extra recursive schema or coinductive subtyping problem separate. Every new implication needs its own proof, controls, independent review and clean verification. Bounded search cannot prove nonexistence.
