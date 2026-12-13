# TLCA 13 · Intersection type inhabitation

[Read the combined paper](output/pdf/inhabitation.pdf) · [Check the proofs](formal/README.md) · [See the exact questions](research/problem.md)

The first two pages list the results and explain the proofs. The appendices give the full arguments and link to Lean. [Rebuild the reading copy](research/approaches/A051.md).

**Closed inhabitation is undecidable in HL, CDZ and DHM.** The [four-page proof and appendices](output/pdf/families.pdf) encode a directed graph using the two atoms ω and φ. [Lean](formal/FrontierResearch/Family/Closure.lean) checks both directions starting with arbitrary formulas under all assignments, including universal closure. [Lean rules out a Turing machine decider](formal/FrontierResearch/Computability/Standard.lean) by proving dyadic undecidability from a diagonal argument.

**Closed inhabitation is decidable for Sc.** The [four-page paper](output/pdf/boolean.pdf) reduces arbitrary Sc inputs to first-order Boolean algebra. [Lean](formal/FrontierResearch/Boolean/Decision.lean) checks the model comparison in both directions and produces a closed first-order sentence. [The Lean decision procedure](formal/FrontierResearch/Tarski/Validity.lean) proves Tarski’s theorem by finite split profiles.

[Four-page appendix](output/pdf/internal.pdf) · [Boolean decision proof](research/claims/C021.md) · [Machine lower bounds](research/claims/C022.md). The two known conclusions now have direct Lean proofs. No published theorem is needed as an assumption.

**Every finite HR type has a closed inhabitant.** Start with the identity and add unused arguments. For instance, λy.λx.x has both ω and φ → ω. This uses the unrestricted typing rules in [Alessi et al.](https://www.di.unito.it/~dezani/papers/abdtcs.pdf). Requiring every binder to be used would change the problem.

[Two-page proof](output/pdf/hr.pdf) · [Lean check](formal/README.md) · [Original problem](https://tlca.di.unito.it/opltlca/problem13.pdf) · [Exact rules](research/problem.md) · [Sources](sources/README.md)

| Question | Result in this repository |
| --- | --- |
| HR | [Yes at every type](formal/FrontierResearch/HR.lean) |
| Sc | [Decidable for all finite inputs](research/claims/C009.md) · [Run the evaluator](research/claims/C010.md) |
| HL, CDZ, DHM | [Undecidable in all three](research/claims/C015.md). [Common-position algorithm](output/pdf/stacks.pdf) for the smaller fragment with atomic inputs and result ω. |
| HL and CDZ | [Closed existence agrees on all HL types](output/pdf/conserve.pdf). The witness may change. |
| HL, CDZ, DHM | [A joint Peirce type](research/claims/C011.md) defeats classical implication on aligned paths. |
| Sc and DHM | [The same terms inhabit every common type](research/claims/C007.md), including arbitrary higher-order types. |
| CDZ and DHM | [Erasing φ can create a closed inhabitant](output/pdf/reflection.pdf). |
| Curry D with finite ground equations | [Undecidable for every fixed theory](output/pdf/recursive.pdf). [Lean reduction](formal/FrontierResearch/Recursive/Reduction.lean) and [ordinary lower bound](sources/recursive.md) |
| Curry D with ordered unfolding | [Undecidable for every fixed guarded table](output/pdf/regular.pdf). [Lean reduction](formal/FrontierResearch/Regular.lean) |

**Two fresh recursive names make each of the five systems undecidable.** [The extension proof](output/pdf/extensions.pdf) uses the fixed equations from TLCA 11 under either ground congruence or ordered unfolding. The extra names matter. The original HR theorem applies to every old type. The first fresh atom has no closed witness. [Precise interpretation](sources/extensions.md) · [Lean](formal/FrontierResearch/Extensions.lean)

**Recursive D also admits a direct reduction.** [The two equations of TLCA 11](output/pdf/twonames.pdf) already give undecidability on exactly their two labels, for both conversion readings. [The Lean corollary](formal/FrontierResearch/TwoNames/Corollary.lean) also gives a direct route to the one-label results.

The two general reductions in the table use an unbounded supply of atoms. [One unused atom suffices](output/pdf/oneatom.pdf) even on a fixed finite alphabet. [Lean](formal/FrontierResearch/OneAtom/Alphabet.lean) checks this with every intermediate judgment restricted to that one label. A different fixed theory using every label needs its own argument. The original proofs use the [ordinary lower bound and syntax comparison](sources/recursive.md). The direct route uses only the dyadic lower bound.

Run the [Scott decision program](scripts/scott.py) with Python 3.12. For example, `python3.12 scripts/scott.py '((ω → ω) → ω) → ω'` returns `INHABITED`. The [appendix](output/pdf/invariants.pdf) proves why the finite calculation includes infinite Boolean algebras. Its implementation is separate from the Lean proof.

With Lean 4.33.1 and Python 3.12, run the following from the root for a fresh checkout, repository tests, named declaration audits and kernel replay. No external Lean packages are needed.

```sh
python3.12 scripts/reproduce.py --formal --output "$(mktemp -d -t TLCA-13-check)/receipt"
```

See [the formal guide](formal/README.md) for the mathematical dependencies and the meaning of the verification fields.

[State](STATE.md) · [Plan](research/PLAN.md) · [Index](research/INDEX.md) · [Evaluator and limits](research/claims/C010.md)
