# TLCA 13 · Intersection type inhabitation

**Every finite HR type has a closed inhabitant.** Start with the identity and add unused arguments. For instance, λy.λx.x has both ω and φ → ω. This uses the unrestricted typing rules in [Alessi et al.](https://www.di.unito.it/~dezani/papers/abdtcs.pdf). Requiring every binder to be used would change the problem.

[Two-page proof](output/pdf/hr.pdf) · [Lean check](formal/README.md) · [Original problem](https://tlca.di.unito.it/opltlca/problem13.pdf) · [Exact rules](research/problem.md) · [Sources](sources/README.md)

| Question | Result in this repository |
| --- | --- |
| HR | [Yes at every type](formal/FrontierResearch/HR.lean) |
| HL, Sc, CDZ, DHM | [No at ω](formal/FrontierResearch/Control.lean). [Two types inhabited separately can fail together](research/claims/C004.md). General decision problems remain open here. |
| Curry D with finite ground equations | [Undecidable for every fixed theory](output/pdf/recursive.pdf). [Lean reduction](formal/FrontierResearch/Recursive/Reduction.lean) and [ordinary lower bound](sources/recursive.md) |
| Curry D with ordered unfolding | [Undecidable for every fixed guarded table](output/pdf/regular.pdf). [Lean reduction](formal/FrontierResearch/Regular.lean) |

The two recursive results require infinitely many available atoms. Their Lean proofs establish reductions. The mathematical corollaries use the [ordinary lower bound and syntax comparison](sources/recursive.md).

With Lean 4.33.1 and Python 3.12, run `python3.12 scripts/check_formal.py`. No external Lean packages are needed.

[State](STATE.md) · [Plan](research/PLAN.md) · [Index](research/INDEX.md) · [Claim and limitations](research/claims/C001.md)
