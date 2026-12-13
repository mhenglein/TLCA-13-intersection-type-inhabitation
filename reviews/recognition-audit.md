# Technical review of the recognition results

13 December 2026. A separate read-only reviewer compared [the proof snapshot](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/commit/248511795c7594e489a4dcc4ac71e5f41358d0fa) with the sources for [issue 75](https://github.com/mhenglein/TLCA-13-intersection-type-inhabitation/issues/75). This is the integrator’s summary. The reviewer did not edit or run the build.

**Finding.** No blocking objection. Preserve the distinction between a positive search, which may diverge, and a decision procedure for ordered tree equality. The paper and [verification guide](../formal/README.md) now make the distinction explicit.

| Check | Evidence |
| --- | --- |
| Source fidelity | [TLCA 13](https://tlca.di.unito.it/opltlca/problem13.pdf), pp. 1–2. [Alessi et al.](https://www.di.unito.it/~dezani/papers/abdtcs.pdf), author PDF pp. 4–12, Definitions 1–2, 11–12, 14 and Figures 1–4. [Rules](../formal/FrontierResearch/Rules.lean) keeps the alphabets separate. Meet pairing gives the equivalent meet laws. Lookup allows weakening. The universal rule can type an open subject, so empty-context typing needs the separate closure condition. |
| Partial execution | [Tape](../formal/FrontierResearch/Computability/Tape.lean), lines 328–393, reconstructs a finite accepting run. Neither rejection nor a missing transition can yield the leaf. [Negative](../formal/FrontierResearch/Computability/Negative.lean), lines 15–48, assumes distinct halts. Lookup takes the first match, even with duplicate table entries. This is a deterministic interpretation of such tables. |
| Positive search | [Order](../formal/FrontierResearch/Recognition/Order.lean), lines 102–132, and [Typing](../formal/FrontierResearch/Recognition/Typing.lean), lines 117–199, cover all constructors. Successful results contain the derivation. [Search](../formal/FrontierResearch/Recognition/Search.lean) returns one closed witness. |
| Recursive cases | [Curry](../formal/FrontierResearch/Recognition/Curry.lean) tracks restricted derivations and recovers the unrestricted judgment. [Finite pruning](../formal/FrontierResearch/Recognition/RecursiveRegular.lean) checks the full existential bisimulation condition. Both inputs and every observed row contribute subterms. No conversion oracle enters the test. |
| Enlarged alphabets | [Extended](../formal/FrontierResearch/Recognition/Extended.lean) keeps the old order on old types. Structural rules require legal types. Application, same-subject meets, subsumption endpoints, conversion and closure match the original judgments. [Contracts](../formal/Contracts.lean) tests both concrete conversions and the negative results on legal inputs. |

The recursive interpretation remains the explicit ground and guarded table problem. This review gives no conclusion for other recursive formalisms and makes no priority judgment.
