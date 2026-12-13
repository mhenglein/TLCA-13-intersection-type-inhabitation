# TLCA 13 · Intersection type inhabitation

**Every finite HR type has a closed inhabitant.** Start with the identity and add unused arguments. For instance, λy.λx.x has both ω and φ → ω. This uses the unrestricted typing rules in [Alessi et al.](https://www.di.unito.it/~dezani/papers/abdtcs.pdf). Requiring every binder to be used would change the problem.

[Two-page proof](output/pdf/hr.pdf) · [Lean check](formal/README.md) · [Original problem](https://tlca.di.unito.it/opltlca/problem13.pdf) · [Exact rules](research/problem.md) · [Sources](sources/README.md)

| Question | Result in this repository |
| --- | --- |
| HR | [Yes at every type](formal/FrontierResearch/HR.lean) |
| HL, Sc, CDZ, DHM | [Common-position algorithm](output/pdf/stacks.pdf) for atomic inputs and result ω. General decision problems remain open here. |
| Sc and DHM | [The same terms inhabit every common type](research/claims/C007.md), including arbitrary higher-order types. |
| CDZ and DHM | [Erasing φ can create a closed inhabitant](output/pdf/reflection.pdf). |
| Curry D with finite ground equations | [Undecidable for every fixed theory](output/pdf/recursive.pdf). [Lean reduction](formal/FrontierResearch/Recursive/Reduction.lean) and [ordinary lower bound](sources/recursive.md) |
| Curry D with ordered unfolding | [Undecidable for every fixed guarded table](output/pdf/regular.pdf). [Lean reduction](formal/FrontierResearch/Regular.lean) |

The two recursive results require infinitely many available atoms. Their Lean proofs establish reductions. The mathematical corollaries use the [ordinary lower bound and syntax comparison](sources/recursive.md).

With Lean 4.33.1 and Python 3.12, run `python3.12 scripts/check_formal.py`. No external Lean packages are needed.

[State](STATE.md) · [Plan](research/PLAN.md) · [Index](research/INDEX.md) · [Latest proof and limits](research/claims/C008.md)
