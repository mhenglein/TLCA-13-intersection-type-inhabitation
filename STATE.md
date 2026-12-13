# Research state

[The problem](research/problem.md) asks for closed inhabitation. [A001](research/approaches/A001.md) fixes the five alphabets. [C001](research/claims/C001.md) covers HR with ordinary abstraction and classifies ω in the five systems.

| Input | Evidence and next test |
| --- | --- |
| HR | All finite types inhabited. The λI restriction excludes the first nontrivial witness in the sequence. |
| HL | [C012](research/claims/C012.md) reduces this problem to CDZ on the same types. A lower bound for HL would transfer to CDZ. |
| Sc | [C009](research/claims/C009.md) decides all finite inputs by first-order Boolean algebra. [C010](research/claims/C010.md) gives the evaluator. |
| CDZ | Erasing φ can create a witness by C008. Omitting Ω gives exactly the HL existence problem by C012. |
| DHM | [C007](research/claims/C007.md) proves conservativity over Sc. [C008](research/claims/C008.md) rules out reflection by φ erasure. |
| Finite E | [C002](research/claims/C002.md) transfers ordinary undecidability for each fixed finite ground E in Curry D. |
| Regular trees | [C003](research/claims/C003.md) covers fixed guarded tables in D with ordered-tree equality. |
| Finite alphabet | [C014](research/claims/C014.md) covers both conversions with a single unused atom, including ordinary one-atom D. The two-label example in TLCA 11 uses both labels. |

[C004](research/claims/C004.md) rules out the single truth-value test of C001 for HL, Sc, CDZ and DHM. C009 uses partitions of Boolean algebras. [C005](research/claims/C005.md) decides any number of rows with atomic inputs ending in ω, including three rows that agree only in pairs. This fragment result is subsumed for Sc by C009. [C011](research/claims/C011.md) refutes a direct extension of the Sc test by using two stages for mixed results. [C013](research/claims/C013.md) excludes substituting ω or φ for each free atom in every possible way as a general lower-bound proof. The general φ-sensitive problems remain.

The [plan](research/PLAN.md) separates prior work from these obligations. No priority claim. Proof revision 611c8b3, paper ba625be. Codex TLCA-13 owns serialized integration. Ground-equation proof 4434c42. Ordered-tree proof 62e8c1f. Projection proof 14000e4. Stream proof 7788e00. Signature proof a5cbf85. Erasure counterexample 6101b5f. Sc compiler 03d904b. Reference evaluator 76d5aaa. Peirce proof cb7e7f2. HL conservativity 07664c8. Binary substitution counterexample 042e902. One-atom reduction fe01cbb. No other writers.
