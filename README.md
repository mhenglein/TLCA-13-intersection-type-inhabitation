# TLCA 13 · Intersection type inhabitation

**Closed inhabitation is decidable for Sc.** The [four-page paper](output/pdf/boolean.pdf) reduces arbitrary Sc inputs to first-order Boolean algebra. [Lean](formal/FrontierResearch/Boolean/Sentence.lean) proves the reduction to the finite partition syntax on towers. The comparison of models and Tarski’s decision theorem are ordinary mathematical steps.

**Every finite HR type has a closed inhabitant.** Start with the identity and add unused arguments. For instance, λy.λx.x has both ω and φ → ω. This uses the unrestricted typing rules in [Alessi et al.](https://www.di.unito.it/~dezani/papers/abdtcs.pdf). Requiring every binder to be used would change the problem.

[Two-page proof](output/pdf/hr.pdf) · [Lean check](formal/README.md) · [Original problem](https://tlca.di.unito.it/opltlca/problem13.pdf) · [Exact rules](research/problem.md) · [Sources](sources/README.md)

| Question | Result in this repository |
| --- | --- |
| HR | [Yes at every type](formal/FrontierResearch/HR.lean) |
| Sc | [Decidable for all finite inputs](research/claims/C009.md) · [Run the evaluator](research/claims/C010.md) |
| HL, CDZ, DHM | [Common-position algorithm](output/pdf/stacks.pdf) for atomic inputs and result ω. General decision problems remain open here. |
| HL and CDZ | [Closed existence agrees on all HL types](output/pdf/conserve.pdf). The witness may change. |
| HL, CDZ, DHM | [A joint Peirce type](research/claims/C011.md) defeats classical implication on aligned paths. |
| Sc and DHM | [The same terms inhabit every common type](research/claims/C007.md), including arbitrary higher-order types. |
| CDZ and DHM | [Erasing φ can create a closed inhabitant](output/pdf/reflection.pdf). |
| Curry D with finite ground equations | [Undecidable for every fixed theory](output/pdf/recursive.pdf). [Lean reduction](formal/FrontierResearch/Recursive/Reduction.lean) and [ordinary lower bound](sources/recursive.md) |
| Curry D with ordered unfolding | [Undecidable for every fixed guarded table](output/pdf/regular.pdf). [Lean reduction](formal/FrontierResearch/Regular.lean) |

The two reductions above use an unbounded supply of atoms. [One unused atom suffices](output/pdf/oneatom.pdf) even on a fixed finite alphabet. [Lean](formal/FrontierResearch/OneAtom/Alphabet.lean) checks this with every intermediate judgment restricted to that one label. A fixed theory using every label needs a separate argument. The mathematical corollaries use the [ordinary lower bound and syntax comparison](sources/recursive.md).

Run the [Scott decision program](scripts/scott.py) with Python 3.12. For example, `python3.12 scripts/scott.py '((ω → ω) → ω) → ω'` returns `INHABITED`. The [appendix](output/pdf/invariants.pdf) proves why the finite calculation includes infinite Boolean algebras. Its implementation is separate from the Lean proof.

With Lean 4.33.1 and Python 3.12, run `python3.12 scripts/check_formal.py`. No external Lean packages are needed.

[State](STATE.md) · [Plan](research/PLAN.md) · [Index](research/INDEX.md) · [Evaluator and limits](research/claims/C010.md)
