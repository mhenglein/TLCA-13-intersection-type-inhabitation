# TLCA 13 · Intersection type inhabitation

[**Read the paper (PDF)**](output/pdf/inhabitation.pdf) · [LaTeX](paper/inhabitation.tex) · [Lean statements](formal/Contracts.lean) · [Reproduce](#verify-the-proofs)

[TLCA 13](https://tlca.di.unito.it/opltlca/problem13.pdf) asks whether we can decide if a given type has a closed lambda term. We use the [unrestricted rules](research/problem.md) of [Alessi, Barbanera and Dezani-Ciancaglini](https://www.di.unito.it/~dezani/papers/abdtcs.pdf). The same term must inhabit both sides of a meet.

| System | Answer |
| --- | --- |
| HR | [Always yes](formal/FrontierResearch/HR.lean). Identity with enough unused arguments suffices. |
| Sc | [Decidable](formal/FrontierResearch/Tarski/Validity.lean) by a finite test for Boolean algebras. |
| HL, CDZ, DHM | [Undecidable in all three](formal/FrontierResearch/Compiler/Classification.lean), even without Ω in the input. |
| Recursive Curry D | [Undecidable](formal/FrontierResearch/Computability/Negative.lean) for each finite ground theory or guarded unfolding table with a spare name. The two equations in TLCA 11 also suffice on their two names alone. |

**What changed.** [Pages 36–39](output/pdf/compiler.pdf) give a [verified compiler](formal/FrontierResearch/Compiler/Compile.lean) from positive proof search to a deterministic tape machine. It accepts exactly when the search finds a witness. The [negative result](output/pdf/recognition.pdf) uses the same input words and tape model. In HL, CDZ and DHM, even a partial machine cannot accept exactly the uninhabited types.

For example, the machine accepts ω → ω in all five systems. The identity term is a witness. It accepts ω alone only in HR. [Lean controls](formal/FrontierResearch/Compiler/Controls.lean) also test a recursive example and execute a small generated transition table.

**Prior work and limits.** Urzyczyn’s BCD and rank results are prior work. Lean proves the required Boolean algebra and dyadic logic results [internally](output/pdf/internal.pdf). See the [source guide](sources/README.md) for credit. TLCA 13 leaves the recursive base implicit. Other theories using every available name and stronger coinductive subtyping remain outside this classification.

## Papers and LaTeX

The [39-page PDF](output/pdf/inhabitation.pdf) combines the overview and eleven papers. Four further papers stand alone. The editable sources contain their own references.

| Pages in the collection | Paper | Editable source | Reading copy |
| --- | --- | --- | --- |
| 1–2 | Classification and recursive variants | [LaTeX](paper/inhabitation.tex) | [Combined PDF](output/pdf/inhabitation.pdf) |
| 3–4 | Every HR type has a closed inhabitant | [LaTeX](paper/hr.tex) | [PDF](output/pdf/hr.pdf) |
| 5–8 | Deciding Sc by Boolean algebras | [LaTeX](paper/boolean.tex) | [PDF](output/pdf/boolean.pdf) |
| 9–14 | Undecidability in HL, CDZ and DHM | [LaTeX](paper/families.tex) | [PDF](output/pdf/families.pdf) |
| 15–16 | The two equations of TLCA 11 | [LaTeX](paper/twonames.tex) | [PDF](output/pdf/twonames.pdf) |
| 17–18 | Two fresh names in five systems | [LaTeX](paper/extensions.tex) | [PDF](output/pdf/extensions.pdf) |
| 19–23 | Fixed finite ground theories | [LaTeX](paper/recursive.tex) | [PDF](output/pdf/recursive.pdf) |
| 24–25 | Equality of ordered unfoldings | [LaTeX](paper/regular.tex) | [PDF](output/pdf/regular.pdf) |
| 26–28 | One unused atom in Curry D | [LaTeX](paper/oneatom.tex) | [PDF](output/pdf/oneatom.pdf) |
| 29–32 | Proofs of the two decision theorems | [LaTeX](paper/internal.tex) | [PDF](output/pdf/internal.pdf) |
| 33–35 | Recognizing positive and negative instances | [LaTeX](paper/recognition.tex) | [PDF](output/pdf/recognition.pdf) |
| 36–39 | Compiling proof search to one tape | [LaTeX](paper/compiler.tex) | [PDF](output/pdf/compiler.pdf) |
| Supplement | The finite Sc test for infinite algebras | [LaTeX](paper/invariants.tex) | [PDF](output/pdf/invariants.pdf) |
| Supplement | A common argument position | [LaTeX](paper/stacks.tex) | [PDF](output/pdf/stacks.pdf) |
| Supplement | Closed inhabitation in HL and CDZ | [LaTeX](paper/conserve.tex) | [PDF](output/pdf/conserve.pdf) |
| Supplement | Erasing φ | [LaTeX](paper/reflection.tex) | [PDF](output/pdf/reflection.pdf) |

The earlier recursive papers cite Dudenhefner and Rehof. The [direct route](research/claims/C017.md) and [machine proof](research/claims/C022.md) also establish these lower bounds. The [Python Sc evaluator](scripts/scott.py) is separate from the Lean proof.

To [build all PDFs](scripts/build_papers.py) in a fresh directory, install Tectonic (tested with 0.17.0) and run

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install pypdf==6.12.2
.venv/bin/python scripts/build_papers.py
```

Use `--only-cached` for an offline build if the TeX packages are cached.

## Verify the proofs

With Lean and Lake 4.33.1, run the following from a clean checkout. No external Lean packages are needed.

```sh
python3.12 scripts/reproduce.py --formal --output "$(mktemp -d -t TLCA-13-check)/receipt"
```

[Formal guide](formal/README.md) · [Research state](STATE.md) · [Plan](research/PLAN.md) · [Evidence index](research/INDEX.md) · [Reviews and release checks](research/approaches/A055.md)
