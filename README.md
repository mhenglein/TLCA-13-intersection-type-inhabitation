# TLCA 13 · Intersection type inhabitation

[**Read the paper (PDF)**](output/pdf/inhabitation.pdf) · [LaTeX](paper/inhabitation.tex) · [Download all sources](https://raw.githubusercontent.com/mhenglein/TLCA-13-intersection-type-inhabitation/main/output/tlca13-latex.zip) · [Lean statements](formal/Contracts.lean) · [Reproduce](#verify-the-proofs)

[TLCA 13](https://tlca.di.unito.it/opltlca/problem13.pdf) asks whether we can decide if a given type has a closed lambda term. We use the [unrestricted rules](research/problem.md) of [Alessi, Barbanera and Dezani-Ciancaglini](https://www.di.unito.it/~dezani/papers/abdtcs.pdf). The same term must inhabit both sides of a meet.

| Claim | Article | Lean declaration | Replay from the root |
| --- | --- | --- | --- |
| HR has a closed inhabitant at every finite type. | [I](output/pdf/hr.pdf) | [`HR.hr_all`](formal/FrontierResearch/HR.lean#L45) | `sh scripts/replay.sh HR` |
| Sc returns true exactly for the inhabited types. | [II](output/pdf/boolean.pdf), [IX](output/pdf/internal.pdf) | [`Tarski.sc_iff`](formal/FrontierResearch/Tarski/Validity.lean#L88) | `sh scripts/replay.sh Tarski.Validity` |
| In HL, CDZ and DHM, dyadic validity on all nonempty graphs is equivalent to inhabitation of the translated type. | [III](output/pdf/families.pdf) | [`Family.reduction`](formal/FrontierResearch/Family/Reduction.lean#L70) | `sh scripts/replay.sh Family.Reduction` |
| HL, CDZ and DHM are each undecidable on the Ω-free grammar below. | [III](output/pdf/families.pdf), [IX](output/pdf/internal.pdf) | [`Computability.restricted_undecidable`](formal/FrontierResearch/Computability/Finite.lean#L58) | `sh scripts/replay.sh Computability.Finite` |
| In those three systems no partial tape machine recognises exactly the negative instances, even on that grammar. | [X](output/pdf/recognition.pdf) | [`Computability.restricted_neg`](formal/FrontierResearch/Computability/Finite.lean#L66) | `sh scripts/replay.sh Computability.Finite` |
| In all five systems search succeeds exactly on positive instances. | [X](output/pdf/recognition.pdf) | [`Recognition.search_iff`](formal/FrontierResearch/Recognition/Search.lean#L55) | `sh scripts/replay.sh Recognition.Search` |
| Deterministic tape machines recognise the positives in all five systems. | [XI](output/pdf/compiler.pdf) | [`Compiler.all_positive`](formal/FrontierResearch/Compiler/Finite.lean#L50) | `sh scripts/replay.sh Compiler.Finite` |

The restricted inputs are **B → ω**, where B is ω, φ or **(A → C → ω) ∩ (D → E → ω)** and each of A, C, D and E follows the same grammar. The full rules remain available, including Ω where permitted. The commands above build the imports and check the named source again with Lean 4.33.1. [Full verification](#verify-the-proofs) also checks the public statements, audits axioms and replays the library in a fresh kernel.

**How far the three systems agree.** The [graph translation](output/pdf/families.pdf) uses one binary relation, implication and universal quantification without equality. Validity includes infinite graphs. Every valid sentence gives one [common six-rule witness](formal/FrontierResearch/Family/Reduction.lean#L81). For general mask formulas, [one fixed argument type per system](formal/FrontierResearch/Family/Synchronized.lean#L254) reduces full inhabitation to six-rule inhabitation on the prefixed input. DHM then implies HL and CDZ, strictly. The larger grammar above has [examples in both directions](research/claims/C027.md). These results extend the paper edition. Replay them with `sh scripts/replay.sh Family.Synchronized Family.Boundary Family.Reverse`.

[Recursive Curry D](formal/FrontierResearch/Computability/Negative.lean) is undecidable for each finite ground theory or guarded unfolding table with a spare name. The two equations in TLCA 11 also suffice on their two names alone.

For example, the compiled search accepts ω → ω in all five systems. The identity term is a witness. It accepts ω alone only in HR. [Lean controls](formal/FrontierResearch/Compiler/Controls.lean) also test a recursive example and execute a small generated transition table.

**Prior work and limits.** Urzyczyn’s BCD and rank results are prior work. Lean proves the required Boolean algebra and dyadic logic results [internally](output/pdf/internal.pdf). See the [source guide](sources/README.md) for credit. TLCA 13 leaves the recursive base implicit. Other theories using every available name and stronger coinductive subtyping remain outside this classification.

## Papers and LaTeX

The [collected paper](output/pdf/inhabitation.pdf) combines the overview and eleven articles. The same sources also produce the individual articles. Four more papers appear as supplements. All share a [bibliography](paper/references.bib) and [LaTeX style](paper/tlca.sty).

| Part | Paper | Editable source | Reading copy |
| --- | --- | --- | --- |
| Overview | Classification and recursive variants | [LaTeX](paper/inhabitation.tex) | [Combined PDF](output/pdf/inhabitation.pdf) |
| I | Every HR type has a closed inhabitant | [LaTeX](paper/hr.tex) | [PDF](output/pdf/hr.pdf) |
| II | Deciding Sc by Boolean algebras | [LaTeX](paper/boolean.tex) | [PDF](output/pdf/boolean.pdf) |
| III | Undecidability in HL, CDZ and DHM | [LaTeX](paper/families.tex) | [PDF](output/pdf/families.pdf) |
| IV | The two equations of TLCA 11 | [LaTeX](paper/twonames.tex) | [PDF](output/pdf/twonames.pdf) |
| V | Two fresh names in five systems | [LaTeX](paper/extensions.tex) | [PDF](output/pdf/extensions.pdf) |
| VI | Fixed finite ground theories | [LaTeX](paper/recursive.tex) | [PDF](output/pdf/recursive.pdf) |
| VII | Equality of ordered unfoldings | [LaTeX](paper/regular.tex) | [PDF](output/pdf/regular.pdf) |
| VIII | One unused atom in Curry D | [LaTeX](paper/oneatom.tex) | [PDF](output/pdf/oneatom.pdf) |
| IX | Proofs of the two decision theorems | [LaTeX](paper/internal.tex) | [PDF](output/pdf/internal.pdf) |
| X | Recognizing positive and negative instances | [LaTeX](paper/recognition.tex) | [PDF](output/pdf/recognition.pdf) |
| XI | Compiling proof search to one tape | [LaTeX](paper/compiler.tex) | [PDF](output/pdf/compiler.pdf) |
| Supplement | The finite Sc test for infinite algebras | [LaTeX](paper/invariants.tex) | [PDF](output/pdf/invariants.pdf) |
| Supplement | A common argument position | [LaTeX](paper/stacks.tex) | [PDF](output/pdf/stacks.pdf) |
| Supplement | Closed inhabitation in HL and CDZ | [LaTeX](paper/conserve.tex) | [PDF](output/pdf/conserve.pdf) |
| Supplement | Erasing φ | [LaTeX](paper/reflection.tex) | [PDF](output/pdf/reflection.pdf) |

The earlier recursive papers cite Dudenhefner and Rehof. The [direct route](research/claims/C017.md) and [machine proof](research/claims/C022.md) also establish these lower bounds. The [Python Sc evaluator](scripts/scott.py) is separate from the Lean proof.

### Build the papers

Use Python 3.12 and Tectonic 0.17.0. From the repository root or the unpacked [standalone source package](output/tlca13-latex.zip), run

```sh
python3.12 scripts/build_papers.py
```

The [build script](scripts/build_papers.py) prints a fresh directory under `work/`. It produces all 16 PDFs, checks the final LaTeX and BibTeX logs and recreates the ZIP. Add `--only-cached` for an offline build after the TeX packages are cached. No Python packages are required. [Single-article instructions](paper/BUILD.txt) · [Edition checks and independent review](research/approaches/A056.md)

## Verify the proofs

With Lean and Lake 4.33.1, run the following from a clean checkout. No external Lean packages are needed.

```sh
python3.12 scripts/reproduce.py --formal --output "$(mktemp -d -t TLCA-13-check)/receipt"
```

[Formal guide](formal/README.md) · [Research state](STATE.md) · [Plan](research/PLAN.md) · [Evidence index](research/INDEX.md) · [Reviews and release checks](research/approaches/A055.md)
